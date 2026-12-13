// Pedalera multiefectos + sintetizador + batería + looper multipista
// para Nintendo DS/DSi (libnds + libfat).
// Entrada: micrófono (guitarra). Salida: audífonos (USA AUDÍFONOS).
//
// SELECT cambia de página: 0 = EFECTOS, 1 = LOOPER/CANCION, 2 = SYNTH
//
// PAGINA 0 - EFECTOS (afectan a guitarra, piano y batería)
//   A Distorsión   B Delay   X Trémolo   Y Chorus   L Bitcrusher   R Gate
//   Cruz arriba/abajo = volumen maestro
//   Táctil: toca el nombre para activar, toca la barra para ajustar
//
// PAGINA 1 - LOOPER / CANCION
//   START      play / stop
//   A          grabar en la pista elegida (la primera pista fija el largo del loop
//              en compases completos según el BPM; pulsa A otra vez para terminar.
//              Las demás graban un ciclo completo, empezando al inicio del loop)
//   Izq/Der    elegir pista (4 pistas)
//   B          mute / activar pista elegida
//   X          borrar pista elegida     Y  borrar todo
//   Arriba/Abajo  cantidad de secciones de la canción (1..8)
//   Táctil     cuadrícula: celda = qué pistas suenan en cada sección
//              [GUARDAR] [CARGAR] proyecto en la SD
//              BPM [-] [+] y METRO (metrónomo). El BPM se bloquea cuando ya hay loop
//   L          reproducir la canción (sección 1 -> N, un loop por sección)
//   R          exportar la canción a /pedalera_mix.wav
//
// PAGINA 2 - SYNTH
//   Táctil     piano (1 octava + Do). Toca las teclas, también arrastrando
//   A bombo  B caja  X hi-hat  Y tom
//   Izq/Der    instrumento (piano, órgano, cuadrada, sierra, triángulo)
//   Arriba/Abajo  octava
//   L          mic on/off (apaga la guitarra para grabar solo teclas/batería)
//   R          grabar en la pista elegida     START play/stop

#include <nds.h>
#include <fat.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define SAMPLE_RATE   16000
#define BUF_SAMPLES   1024            // total (dos mitades)
#define DELAY_SIZE    8192
#define CHORUS_SIZE   512

#define NUM_TRACKS    4
#define MAX_SECONDS   12              // por pista: 4 x 12 s x 32 KB/s = ~1.5 MB
#define MAX_LEN       (SAMPLE_RATE * MAX_SECONDS)
#define SONG_MAX      8
#define CELL_COL0     3

#define ENVMAX        (1 << 24)

#define CS_BEGIN { int _irq = enterCriticalSection();
#define CS_END   leaveCriticalSection(_irq); }

// ---------------------------------------------------------------- efectos
enum { FX_DIST, FX_DELAY, FX_TREM, FX_CHORUS, FX_CRUSH, FX_GATE, FX_COUNT };

static const char *fxName[FX_COUNT] = {
    "DISTORSION", "DELAY", "TREMOLO", "CHORUS", "BITCRUSH", "NOISE GATE"
};

static volatile bool fxOn[FX_COUNT];
static volatile int  fxParam[FX_COUNT];   // 0..255
static volatile int  masterVol = 8;       // 0..16

static u16 micBuf[BUF_SAMPLES] __attribute__((aligned(32)));
static s16 outBuf[BUF_SAMPLES] __attribute__((aligned(32)));

static s16 delayBuf[DELAY_SIZE];
static s16 chorusBuf[CHORUS_SIZE];
static int delayPos = 0, chorusPos = 0;
static u32 lfoChorus = 0, lfoTrem = 0;
static int dcOffset = 2048 << 8;
static int gateEnv = 0;
static int crushHold = 0, crushCount = 0;

// ---------------------------------------------------------------- synth + batería
enum { W_PIANO, W_ORGAN, W_SQUARE, W_SAW, W_TRI, W_COUNT };
static const char *waveName[W_COUNT] = { "PIANO", "ORGANO", "CUADRADA", "SIERRA", "TRIANGULO" };
static const char *noteName[12] = { "C", "C#", "D", "D#", "E", "F", "F#", "G", "G#", "A", "A#", "B" };

static u32 noteInc[128];                  // incremento de fase de 32 bits por nota MIDI
static volatile bool synGate = false;
static volatile int  synNote = 60;
static volatile int  synWave = W_PIANO;
static volatile int  synOct  = 4;
static volatile bool micEnabled = true;
static volatile u8   drumTrig = 0;        // bit0 bombo, bit1 caja, bit2 hihat, bit3 tom

static u32 synPhase = 0, synInc = 0;
static int synEnv = 0;

#define KICK_START 40265318u              // 150 Hz
#define KICK_BASE  12079596u              //  45 Hz
#define SNARE_INC  48318382u              // 180 Hz
#define TOM_START  59055800u              // 220 Hz
#define TOM_BASE   29527900u              // 110 Hz

static int kickEnv = 0, snareEnv = 0, hatEnv = 0, tomEnv = 0;
static u32 kickPh = 0, snarePh = 0, tomPh = 0;
static u32 kickDelta = 0, tomDelta = 0;
static int hatPrev = 0;
static u32 rng = 2463534242u;

// ---------------------------------------------------------------- looper
enum { REC_NONE, REC_FIRST, REC_ARMED, REC_ACTIVE };

static s16 *tracks[NUM_TRACKS];
static volatile bool hasTrack[NUM_TRACKS];
static volatile int  loopLen = 0;         // muestras; 0 = aún no hay loop
static volatile int  pos = 0;
static volatile int  recLen = 0;
static volatile int  recTrack = 0;
static volatile int  recState = REC_NONE;
static volatile bool transport = false;
static volatile bool songMode = false;
static volatile int  secIdx = 0;
static volatile u8   playMask = 0x0F;     // pistas activas en modo loop libre
static volatile u8   songMask[SONG_MAX];  // pistas activas por sección
static volatile int  songLen = 4;
static volatile int  bpm = 100;
static volatile int  loopBpm = 100;
static volatile bool metroOn = false;

static int  selTrack = 0;
static int  page = 0;
static bool dirty = true;
static bool needStatic = false;
static bool fatOK = false;
static char statusMsg[32] = "";

static inline int clamp16(int v) {
    if (v > 32767) return 32767;
    if (v < -32768) return -32768;
    return v;
}

// Triángulo 0..256 a partir de una fase de 16 bits (para LFOs)
static inline int tri(u32 phase) {
    int p = (phase >> 7) & 0x1FF;   // 0..511
    return p < 256 ? p : 511 - p;
}

// Triángulo de audio a partir de una fase de 32 bits: -32768..32766
static inline int triw(u32 ph) {
    int t = ph >> 16;
    int v = t < 32768 ? t : 65535 - t;
    return v * 2 - 32768;
}

static inline int rnd16(void) {
    rng ^= rng << 13;
    rng ^= rng >> 17;
    rng ^= rng << 5;
    return (int)((s32)rng >> 16);   // -32768..32767
}

// Un sample de sintetizador + batería
static inline int synthSample(void) {
    int out = 0;

    // --- melódico (monofónico) ---
    if (synGate) {
        if (synWave == W_PIANO) {
            synEnv -= (synEnv >> 14) + 1;
        } else {
            synEnv += ENVMAX >> 7;
            if (synEnv > ENVMAX) synEnv = ENVMAX;
        }
    } else if (synEnv > 0) {
        synEnv -= (synEnv >> 10) + 1;
    }
    if (synEnv < 0) synEnv = 0;

    if (synEnv > 0) {
        synPhase += synInc;
        int w;
        switch (synWave) {
            case W_PIANO:
                w = (triw(synPhase) * 4 + triw(synPhase * 2) * 2 + triw(synPhase * 3)) >> 3;
                break;
            case W_ORGAN:
                w = (triw(synPhase) * 4 + triw(synPhase * 2) * 2 + triw(synPhase * 4)) >> 3;
                break;
            case W_SQUARE:
                w = (synPhase & 0x80000000u) ? 14000 : -14000;
                break;
            case W_SAW:
                w = ((s32)synPhase) >> 17;      // -16384..16383
                break;
            default:
                w = triw(synPhase) >> 1;
                break;
        }
        out += (w * (synEnv >> 9)) >> 16;
    }

    // --- bombo ---
    if (kickEnv > 0) {
        kickDelta -= kickDelta >> 10;
        kickPh += KICK_BASE + kickDelta;
        out += (((triw(kickPh) * (kickEnv >> 9)) >> 15)) >> 1;
        kickEnv -= (kickEnv >> 11) + 1;
        if (kickEnv < 0) kickEnv = 0;
    }

    // --- caja ---
    if (snareEnv > 0) {
        snarePh += SNARE_INC;
        int s = rnd16() + (triw(snarePh) >> 1);
        out += (((s * (snareEnv >> 9)) >> 15)) >> 2;
        snareEnv -= (snareEnv >> 11) + 1;
        if (snareEnv < 0) snareEnv = 0;
    }

    // --- hi-hat ---
    if (hatEnv > 0) {
        int n = rnd16();
        int hp = n - hatPrev;
        hatPrev = n;
        out += (((hp * (hatEnv >> 9)) >> 15)) >> 3;
        hatEnv -= (hatEnv >> 9) + 1;
        if (hatEnv < 0) hatEnv = 0;
    }

    // --- tom ---
    if (tomEnv > 0) {
        tomDelta -= tomDelta >> 10;
        tomPh += TOM_BASE + tomDelta;
        out += (((triw(tomPh) * (tomEnv >> 9)) >> 15)) >> 1;
        tomEnv -= (tomEnv >> 12) + 1;
        if (tomEnv < 0) tomEnv = 0;
    }

    return out;
}

// Cadena de efectos sobre guitarra + synth (sin volumen maestro)
static inline int processFx(int raw) {
    // Quitar DC del micrófono
    dcOffset += ((raw << 8) - dcOffset) >> 9;
    int x = micEnabled ? ((raw - (dcOffset >> 8)) << 4) : 0;   // 12 bits -> 16 bits

    x += synthSample();
    x = clamp16(x);

    // --- Noise gate ---
    if (fxOn[FX_GATE]) {
        int a = x < 0 ? -x : x;
        gateEnv += (a - gateEnv) >> 6;
        if (gateEnv < fxParam[FX_GATE] * 8) x >>= 3;
    }

    // --- Distorsión ---
    if (fxOn[FX_DIST]) {
        int g = 1 + (fxParam[FX_DIST] >> 2);   // 1..64
        int v = x * g;
        if (v > 14000) v = 14000;
        if (v < -14000) v = -14000;
        x = v * 2;
    }

    // --- Bitcrusher ---
    if (fxOn[FX_CRUSH]) {
        int shift = fxParam[FX_CRUSH] >> 5;       // 0..7
        int hold  = 1 + (fxParam[FX_CRUSH] >> 6); // 1..4
        if (crushCount <= 0) {
            crushHold = (x >> shift) << shift;
            crushCount = hold;
        }
        crushCount--;
        x = crushHold;
    }

    // --- Chorus ---
    chorusBuf[chorusPos] = clamp16(x);
    if (fxOn[FX_CHORUS]) {
        lfoChorus += 6;
        int depth = 1 + (fxParam[FX_CHORUS] >> 4);
        int d = 60 + ((tri(lfoChorus) * depth) >> 4);
        int idx = (chorusPos - d) & (CHORUS_SIZE - 1);
        x = (x + chorusBuf[idx]) >> 1;
    }
    chorusPos = (chorusPos + 1) & (CHORUS_SIZE - 1);

    // --- Trémolo (~5 Hz) ---
    if (fxOn[FX_TREM]) {
        lfoTrem += 20;
        int gain = 256 - ((fxParam[FX_TREM] * tri(lfoTrem)) >> 8);
        x = (x * gain) >> 8;
    }

    // --- Delay (parámetro = tiempo, feedback ~40%) ---
    if (fxOn[FX_DELAY]) {
        int dt = 800 + fxParam[FX_DELAY] * 28;
        int idx = (delayPos - dt) & (DELAY_SIZE - 1);
        int wet = delayBuf[idx];
        delayBuf[delayPos] = clamp16(x + ((wet * 102) >> 8));
        x = clamp16(x + (wet >> 1));
    } else {
        delayBuf[delayPos] = 0;
    }
    delayPos = (delayPos + 1) & (DELAY_SIZE - 1);

    return clamp16(x);
}

// Metrónomo: clic corto, más agudo en el primer tiempo de cada compás
static inline int metroClick(int p, int beat) {
    unsigned int ph = (unsigned int)p % (unsigned int)beat;
    if (ph >= 480) return 0;
    int accent = (((unsigned int)p / (unsigned int)beat) & 3) == 0;
    int amp = (480 - (int)ph) * 12;
    return (ph & (accent ? 4 : 8)) ? amp : -amp;
}

// Termina la primera grabación y fija el largo del loop (en compases enteros)
static void finishFirst(void) {
    if (recLen < SAMPLE_RATE / 4) {          // demasiado corto: se descarta
        recState = REC_NONE;
        recLen = 0;
        return;
    }
    int beat = SAMPLE_RATE * 60 / bpm;
    int bar = beat * 4;
    int bars = (recLen + bar / 2) / bar;
    if (bars < 1) bars = 1;
    int newLen = bars * bar;
    if (newLen > MAX_LEN) {
        bars = MAX_LEN / bar;
        newLen = bars * bar;
    }
    if (newLen > recLen)
        memset(tracks[recTrack] + recLen, 0, (newLen - recLen) * sizeof(s16));

    loopLen = newLen;
    loopBpm = bpm;
    hasTrack[recTrack] = true;
    recState = REC_NONE;
    recLen = 0;
    pos = 0;
    songMode = false;
    transport = true;
}

// Se llama cuando una mitad del buffer del micrófono está llena
static void micCallback(void *completed, int length) {
    u16 *in = (u16 *)completed;
    int n = length / 2;
    int offset = in - micBuf;
    s16 *out = outBuf + offset;

    DC_InvalidateRange(in, length);

    // disparos de batería pendientes
    u8 d = drumTrig;
    if (d) {
        drumTrig = 0;
        if (d & 1) { kickEnv  = ENVMAX; kickPh  = 0; kickDelta = KICK_START - KICK_BASE; }
        if (d & 2) { snareEnv = ENVMAX; }
        if (d & 4) { hatEnv   = ENVMAX; }
        if (d & 8) { tomEnv   = ENVMAX; tomPh   = 0; tomDelta  = TOM_START - TOM_BASE; }
    }

    int beat = SAMPLE_RATE * 60 / (loopLen > 0 ? loopBpm : bpm);

    for (int i = 0; i < n; i++) {
        int live = processFx((int)in[i]);
        int mix = live;

        if (transport) {
            if (recState == REC_FIRST) {
                tracks[recTrack][recLen++] = (s16)live;
                if (recLen >= MAX_LEN) finishFirst();
            } else if (loopLen > 0) {
                if (recState == REC_ARMED && pos == 0) recState = REC_ACTIVE;

                int mask = songMode ? songMask[secIdx] : playMask;
                int sum = 0;
                for (int t = 0; t < NUM_TRACKS; t++) {
                    if (hasTrack[t] && ((mask >> t) & 1) &&
                        !(recState == REC_ACTIVE && t == recTrack))
                        sum += tracks[t][pos];
                }
                mix += sum;

                if (recState == REC_ACTIVE) tracks[recTrack][pos] = (s16)live;

                if (++pos >= loopLen) {
                    pos = 0;
                    if (recState == REC_ACTIVE) {
                        hasTrack[recTrack] = true;
                        recState = REC_NONE;
                    }
                    if (songMode) {
                        secIdx++;
                        if (secIdx >= songLen) {
                            songMode = false;
                            transport = false;
                            secIdx = 0;
                        }
                    }
                }
            }
        }

        // metrónomo: solo se oye, no se graba
        if (metroOn) {
            int p = -1;
            if (recState == REC_FIRST) p = recLen;
            else if (transport && loopLen > 0) p = pos;
            if (p >= 0) mix += metroClick(p, beat);
        }

        out[i] = (s16)clamp16((mix * masterVol) >> 3);
    }
    DC_FlushRange(out, length);
}

// ---------------------------------------------------------------- helpers synth
static void noteOn(int midi) {
    if (midi < 0) midi = 0;
    if (midi > 127) midi = 127;
    CS_BEGIN
    synInc = noteInc[midi];
    if ((!synGate || synNote != midi) && synWave == W_PIANO) synEnv = ENVMAX;
    synNote = midi;
    synGate = true;
    CS_END
}

static void noteOff(void) {
    if (synGate) {
        CS_BEGIN
        synGate = false;
        CS_END
    }
}

static void trigDrum(int bit) {
    CS_BEGIN
    drumTrig |= bit;
    CS_END
}

// ---------------------------------------------------------------- UI
static void setMsg(const char *m) {
    strncpy(statusMsg, m, sizeof(statusMsg) - 1);
    statusMsg[sizeof(statusMsg) - 1] = 0;
    dirty = true;
}

static void printLine(int row, const char *s) {
    iprintf("\x1b[%d;0H%-31.31s", row, s);
}

static void stateText(char *b) {
    if (recState == REC_FIRST) {
        int r10 = recLen * 10 / SAMPLE_RATE;
        siprintf(b, " GRABANDO %d.%ds (A=fin)", r10 / 10, r10 % 10);
    } else if (recState == REC_ARMED) {
        siprintf(b, " grabando al inicio del loop");
    } else if (transport && songMode) {
        siprintf(b, " CANCION seccion %d/%d", secIdx + 1, (int)songLen);
    } else if (transport) {
        int p10 = pos * 10 / SAMPLE_RATE;
        siprintf(b, " PLAY  %d.%ds", p10 / 10, p10 % 10);
    } else {
        siprintf(b, " STOP");
    }
}

static void redrawFx(void) {
    iprintf("\x1b[2J");
    iprintf(" PEDALERA DSi    VOL %2d/16", masterVol);
    for (int i = 0; i < FX_COUNT; i++) {
        int row = 2 + i * 3;
        iprintf("\x1b[%d;0H [%s] %s", row, fxOn[i] ? "ON " : "off", fxName[i]);
        iprintf("\x1b[%d;0H ", row + 1);
        int filled = (fxParam[i] * 28) / 255;
        for (int c = 0; c < 28; c++) iprintf(c < filled ? "#" : ".");
    }
    iprintf("\x1b[22;0H A Dist B Dly X Trem Y Cho");
    iprintf("\x1b[23;0H L Crush R Gate SEL:paginas");
    dirty = false;
}

static void redrawLoop(void) {
    char b[40];
    int len10 = loopLen * 10 / SAMPLE_RATE;

    siprintf(b, " LOOPER   largo: %d.%ds", len10 / 10, len10 % 10);
    printLine(0, b);

    stateText(b);
    printLine(1, b);

    for (int t = 0; t < NUM_TRACKS; t++) {
        const char *st;
        if (recState != REC_NONE && recTrack == t)
            st = (recState == REC_ARMED) ? "espera.." : "GRABANDO";
        else if (!hasTrack[t]) st = "vacia";
        else st = ((playMask >> t) & 1) ? "ON" : "mute";
        siprintf(b, " %cT%d  %s", t == selTrack ? '>' : ' ', t + 1, st);
        printLine(3 + t, b);
    }

    printLine(8, " CANCION (toca la cuadricula)");

    char hdr[40];
    memset(hdr, ' ', sizeof(hdr));
    for (int s = 0; s < SONG_MAX; s++)
        hdr[CELL_COL0 + s * 3 + 1] = (s < songLen) ? ('1' + s) : '.';
    hdr[CELL_COL0 + SONG_MAX * 3] = 0;
    printLine(9, hdr);

    for (int t = 0; t < NUM_TRACKS; t++) {
        char row[40];
        memset(row, ' ', sizeof(row));
        row[0] = 'T';
        row[1] = '1' + t;
        for (int s = 0; s < SONG_MAX; s++) {
            char *c = row + CELL_COL0 + s * 3;
            if (s >= songLen) { c[0] = ' '; c[1] = '.'; c[2] = ' '; }
            else {
                c[0] = '[';
                c[1] = ((songMask[s] >> t) & 1) ? 'x' : ' ';
                c[2] = ']';
            }
        }
        row[CELL_COL0 + SONG_MAX * 3] = 0;
        printLine(10 + t, row);
    }

    char mk[40];
    memset(mk, ' ', sizeof(mk));
    if (transport && songMode && secIdx < SONG_MAX)
        mk[CELL_COL0 + secIdx * 3 + 1] = '^';
    mk[CELL_COL0 + SONG_MAX * 3] = 0;
    printLine(14, mk);

    printLine(15, " START play/stop  A grabar");
    printLine(16, " B mute  X borrar  Y todo");
    printLine(17, " L cancion  R exportar WAV");
    printLine(18, " <> pista  ^v secciones");
    printLine(19, " SELECT: siguiente pagina");
    printLine(20, " [GUARDAR]  [CARGAR]");

    siprintf(b, " BPM %3d [-] [+] METRO %s",
             (int)(loopLen > 0 ? loopBpm : bpm), metroOn ? "ON " : "off");
    printLine(21, b);

    printLine(22, statusMsg);
    dirty = false;
}

static void drawKeyboard(void) {
    static const int bnd[5] = { 1, 2, 4, 5, 6 };

    // zona de teclas negras: filas 13..16
    for (int r = 0; r < 4; r++) {
        char row[40];
        memset(row, ' ', 32);
        row[32] = 0;
        for (int i = 0; i < 8; i++) row[4 * i] = '|';
        for (int k = 0; k < 5; k++) {
            int c = 4 * bnd[k];
            row[c - 1] = '#';
            row[c] = '#';
        }
        printLine(13 + r, row);
    }
    // teclas blancas: filas 17..20
    for (int r = 0; r < 4; r++) {
        char row[40];
        memset(row, ' ', 32);
        row[32] = 0;
        for (int i = 0; i < 8; i++) row[4 * i] = '|';
        if (r == 3) {
            static const char lbl[9] = "CDEFGABC";
            for (int i = 0; i < 8; i++) row[4 * i + 2] = lbl[i];
        }
        printLine(17 + r, row);
    }
}

static void redrawSynth(void) {
    char b[40];

    siprintf(b, " SYNTH  pista T%d  mic:%s", selTrack + 1, micEnabled ? "ON" : "off");
    printLine(0, b);
    siprintf(b, " Onda: %s  Octava: %d", waveName[synWave], (int)synOct);
    printLine(1, b);
    if (synGate) siprintf(b, " Nota: %s%d", noteName[synNote % 12], synNote / 12 - 1);
    else         siprintf(b, " Nota: -");
    printLine(2, b);
    stateText(b);
    printLine(3, b);

    printLine(5, " A bombo B caja X hihat Y tom");
    printLine(6, " <> onda   ^v octava");
    printLine(7, " L mic on/off   R grabar");
    printLine(8, " START play/stop");
    printLine(9, " SELECT: siguiente pagina");
    printLine(11, statusMsg);
    dirty = false;
}

// ---------------------------------------------------------------- SD: WAV y proyecto
static void wr16(FILE *f, u16 v) { fwrite(&v, 2, 1, f); }
static void wr32(FILE *f, u32 v) { fwrite(&v, 4, 1, f); }

static void exportWav(void) {
    if (!fatOK)       { setMsg("no se pudo abrir la SD"); return; }
    if (loopLen <= 0) { setMsg("no hay nada grabado");    return; }

    bool useSong = false;
    for (int s = 0; s < songLen; s++) if (songMask[s]) useSong = true;
    int sections = useSong ? songLen : 1;

    u32 total = (u32)sections * (u32)loopLen;
    u32 bytes = total * 2;

    FILE *f = fopen("/pedalera_mix.wav", "wb");
    if (!f) { setMsg("error al crear el archivo"); return; }

    fwrite("RIFF", 1, 4, f);  wr32(f, 36 + bytes);
    fwrite("WAVEfmt ", 1, 8, f);
    wr32(f, 16); wr16(f, 1); wr16(f, 1);
    wr32(f, SAMPLE_RATE); wr32(f, SAMPLE_RATE * 2);
    wr16(f, 2); wr16(f, 16);
    fwrite("data", 1, 4, f);  wr32(f, bytes);

    static s16 chunk[512];
    for (int s = 0; s < sections; s++) {
        int mask = useSong ? songMask[s] : playMask;
        for (int p = 0; p < loopLen; p += 512) {
            int n = loopLen - p;
            if (n > 512) n = 512;
            for (int i = 0; i < n; i++) {
                int sum = 0;
                for (int t = 0; t < NUM_TRACKS; t++)
                    if (hasTrack[t] && ((mask >> t) & 1)) sum += tracks[t][p + i];
                chunk[i] = (s16)clamp16(sum);
            }
            fwrite(chunk, 2, n, f);
        }
    }
    fclose(f);
    setMsg("guardado: /pedalera_mix.wav");
}

typedef struct {
    char magic[4];
    u32  loopLen, bpm, hasMask, playMask, songLen;
    u8   songMask[SONG_MAX];
} ProjHdr;

static void stopAll(void) {
    CS_BEGIN
    transport = false; songMode = false; recState = REC_NONE; secIdx = 0;
    CS_END
}

static void saveProject(void) {
    if (!fatOK)       { setMsg("no se pudo abrir la SD"); return; }
    if (loopLen <= 0) { setMsg("no hay nada que guardar"); return; }
    stopAll();
    setMsg("guardando...");
    redrawLoop();

    FILE *f = fopen("/pedalera_proyecto.bin", "wb");
    if (!f) { setMsg("error al crear el archivo"); return; }

    ProjHdr h;
    memset(&h, 0, sizeof(h));
    memcpy(h.magic, "PED1", 4);
    h.loopLen = loopLen;
    h.bpm = loopBpm;
    for (int t = 0; t < NUM_TRACKS; t++) if (hasTrack[t]) h.hasMask |= (1u << t);
    h.playMask = playMask;
    h.songLen = songLen;
    for (int s = 0; s < SONG_MAX; s++) h.songMask[s] = songMask[s];

    fwrite(&h, sizeof(h), 1, f);
    for (int t = 0; t < NUM_TRACKS; t++)
        if (hasTrack[t]) fwrite(tracks[t], 2, loopLen, f);
    fclose(f);
    setMsg("proyecto guardado");
}

static void loadProject(void) {
    if (!fatOK) { setMsg("no se pudo abrir la SD"); return; }
    stopAll();

    FILE *f = fopen("/pedalera_proyecto.bin", "rb");
    if (!f) { setMsg("no hay proyecto guardado"); return; }

    ProjHdr h;
    if (fread(&h, sizeof(h), 1, f) != 1 || memcmp(h.magic, "PED1", 4) != 0 ||
        h.loopLen == 0 || h.loopLen > MAX_LEN) {
        fclose(f);
        setMsg("archivo invalido");
        return;
    }

    setMsg("cargando...");
    redrawLoop();

    bool ok = true;
    for (int t = 0; t < NUM_TRACKS && ok; t++) {
        if ((h.hasMask >> t) & 1) {
            if (fread(tracks[t], 2, h.loopLen, f) != h.loopLen) ok = false;
        }
    }
    fclose(f);

    CS_BEGIN
    if (ok) {
        loopLen = h.loopLen;
        bpm = loopBpm = h.bpm < 60 ? 60 : (h.bpm > 200 ? 200 : h.bpm);
        for (int t = 0; t < NUM_TRACKS; t++) hasTrack[t] = (h.hasMask >> t) & 1;
        playMask = h.playMask;
        songLen = (h.songLen < 1) ? 1 : (h.songLen > SONG_MAX ? SONG_MAX : h.songLen);
        for (int s = 0; s < SONG_MAX; s++) songMask[s] = h.songMask[s];
        pos = 0;
    } else {
        loopLen = 0;
        for (int t = 0; t < NUM_TRACKS; t++) hasTrack[t] = false;
    }
    CS_END
    setMsg(ok ? "proyecto cargado" : "archivo incompleto");
}

// ---------------------------------------------------------------- acciones looper
static void actRecord(void) {
    CS_BEGIN
    if (recState == REC_FIRST) {
        finishFirst();
    } else if (recState == REC_ARMED || recState == REC_ACTIVE) {
        recState = REC_NONE;
    } else if (songMode) {
        // no se graba mientras suena la canción
    } else if (loopLen == 0) {
        recTrack = selTrack; recLen = 0; recState = REC_FIRST; transport = true;
    } else {
        recTrack = selTrack;
        if (!transport) { transport = true; pos = 0; }
        recState = REC_ARMED;
    }
    CS_END
    dirty = true;
}

static void actStartStop(void) {
    CS_BEGIN
    if (recState == REC_FIRST) {
        finishFirst();
    } else if (transport) {
        transport = false; songMode = false; recState = REC_NONE; secIdx = 0;
    } else if (loopLen > 0) {
        pos = 0; transport = true;
    }
    CS_END
    dirty = true;
}

static void actPlaySong(void) {
    CS_BEGIN
    if (loopLen > 0 && recState == REC_NONE) {
        songMode = true; secIdx = 0; pos = 0; transport = true;
    }
    CS_END
    dirty = true;
}

static void actClearTrack(void) {
    CS_BEGIN
    hasTrack[selTrack] = false;
    if (recState != REC_NONE && recTrack == selTrack) recState = REC_NONE;
    bool any = false;
    for (int t = 0; t < NUM_TRACKS; t++) if (hasTrack[t]) any = true;
    if (!any) { loopLen = 0; pos = 0; transport = false; songMode = false; }
    CS_END
    dirty = true;
}

static void actClearAll(void) {
    CS_BEGIN
    transport = false; songMode = false; recState = REC_NONE;
    loopLen = 0; pos = 0; secIdx = 0;
    for (int t = 0; t < NUM_TRACKS; t++) hasTrack[t] = false;
    CS_END
    setMsg("todo borrado");
}

static void changeBpm(int delta) {
    if (loopLen > 0) { setMsg("BPM fijo: borra todo (Y)"); return; }
    int v = bpm + delta;
    if (v < 60) v = 60;
    if (v > 200) v = 200;
    bpm = v;
    dirty = true;
}

static void goPage(int p) {
    noteOff();
    page = p;
    iprintf("\x1b[2J");
    dirty = true;
    needStatic = (page == 2);
}

// ---------------------------------------------------------------- main
int main(void) {
    consoleDemoInit();

    // tabla de frecuencias MIDI (sin libm): cada nota = anterior * 2^(1/12)
    float fr = 8.1757989f;
    for (int n = 0; n < 128; n++) {
        noteInc[n] = (u32)(fr * 268435.456f);   // f * 2^32 / SAMPLE_RATE
        fr *= 1.0594631f;
    }

    for (int i = 0; i < FX_COUNT; i++) { fxOn[i] = false; fxParam[i] = 128; }
    for (int s = 0; s < SONG_MAX; s++) songMask[s] = 0;

    for (int t = 0; t < NUM_TRACKS; t++) {
        tracks[t] = (s16 *)malloc(MAX_LEN * sizeof(s16));
        hasTrack[t] = false;
        if (!tracks[t]) {
            iprintf("Sin memoria para las pistas.\nBaja MAX_SECONDS.");
            while (1) swiWaitForVBlank();
        }
    }

    fatOK = fatInitDefault();

    memset(outBuf, 0, sizeof(outBuf));
    DC_FlushRange(outBuf, sizeof(outBuf));

    soundEnable();
    soundMicRecord(micBuf, sizeof(micBuf), MicFormat_12Bit, SAMPLE_RATE, micCallback);
    soundPlaySample(outBuf, SoundFormat_16Bit, sizeof(outBuf),
                    SAMPLE_RATE, 127, 64, true, 0);

    int frame = 0;
    bool lastGate = false;
    int lastNote = -1;

    while (1) {
        scanKeys();
        u32 down = keysDown();
        u32 held = keysHeld();

        if (down & KEY_SELECT) goPage((page + 1) % 3);

        if (page == 0) {
            // ---------------- EFECTOS
            if (down & KEY_A) { fxOn[FX_DIST]   = !fxOn[FX_DIST];   dirty = true; }
            if (down & KEY_B) { fxOn[FX_DELAY]  = !fxOn[FX_DELAY];  dirty = true; }
            if (down & KEY_X) { fxOn[FX_TREM]   = !fxOn[FX_TREM];   dirty = true; }
            if (down & KEY_Y) { fxOn[FX_CHORUS] = !fxOn[FX_CHORUS]; dirty = true; }
            if (down & KEY_L) { fxOn[FX_CRUSH]  = !fxOn[FX_CRUSH];  dirty = true; }
            if (down & KEY_R) { fxOn[FX_GATE]   = !fxOn[FX_GATE];   dirty = true; }
            if ((down & KEY_UP)   && masterVol < 16) { masterVol++; dirty = true; }
            if ((down & KEY_DOWN) && masterVol > 0)  { masterVol--; dirty = true; }

            if (held & KEY_TOUCH) {
                touchPosition t;
                touchRead(&t);
                int row = t.py / 8;
                int col = t.px / 8;
                if (row >= 2 && row < 2 + FX_COUNT * 3) {
                    int fx = (row - 2) / 3;
                    int sub = (row - 2) % 3;
                    if (sub == 0 && (down & KEY_TOUCH)) {
                        fxOn[fx] = !fxOn[fx]; dirty = true;
                    } else if (sub == 1) {
                        int c = col - 1;
                        if (c < 0) c = 0;
                        if (c > 27) c = 27;
                        fxParam[fx] = (c * 255) / 27;
                        dirty = true;
                    }
                }
            }

        } else if (page == 1) {
            // ---------------- LOOPER / CANCION
            if (down & KEY_START) actStartStop();
            if (down & KEY_A)     actRecord();
            if (down & KEY_B)     { playMask ^= (1 << selTrack); dirty = true; }
            if (down & KEY_X)     actClearTrack();
            if (down & KEY_Y)     actClearAll();
            if (down & KEY_L)     actPlaySong();
            if (down & KEY_R)     { stopAll(); setMsg("exportando..."); redrawLoop(); exportWav(); }
            if ((down & KEY_LEFT)  && selTrack > 0)              { selTrack--; dirty = true; }
            if ((down & KEY_RIGHT) && selTrack < NUM_TRACKS - 1) { selTrack++; dirty = true; }
            if ((down & KEY_UP)   && songLen < SONG_MAX) { songLen++; dirty = true; }
            if ((down & KEY_DOWN) && songLen > 1)        { songLen--; dirty = true; }

            if (down & KEY_TOUCH) {
                touchPosition t;
                touchRead(&t);
                int row = t.py / 8;
                int col = t.px / 8;
                if (row >= 10 && row < 10 + NUM_TRACKS && col >= CELL_COL0) {
                    int tr = row - 10;
                    int s = (col - CELL_COL0) / 3;
                    if (s < songLen) { songMask[s] ^= (1 << tr); dirty = true; }
                } else if (row == 20) {
                    if (col >= 1 && col <= 9)        saveProject();
                    else if (col >= 12 && col <= 19) loadProject();
                } else if (row == 21) {
                    if (col >= 9 && col <= 11)        changeBpm(-5);
                    else if (col >= 13 && col <= 15)  changeBpm(+5);
                    else if (col >= 17 && col <= 25)  { metroOn = !metroOn; dirty = true; }
                }
            }

        } else {
            // ---------------- SYNTH
            if (down & KEY_A) trigDrum(1);
            if (down & KEY_B) trigDrum(2);
            if (down & KEY_X) trigDrum(4);
            if (down & KEY_Y) trigDrum(8);
            if (down & KEY_START) actStartStop();
            if (down & KEY_R)     actRecord();
            if (down & KEY_L)     { micEnabled = !micEnabled; dirty = true; }
            if ((down & KEY_LEFT)  && synWave > 0)           { synWave--; dirty = true; }
            if ((down & KEY_RIGHT) && synWave < W_COUNT - 1) { synWave++; dirty = true; }
            if ((down & KEY_UP)    && synOct < 7)            { synOct++; dirty = true; }
            if ((down & KEY_DOWN)  && synOct > 1)            { synOct--; dirty = true; }

            bool played = false;
            if (held & KEY_TOUCH) {
                touchPosition t;
                touchRead(&t);
                int x = t.px, y = t.py;
                if (y >= 104 && y < 168) {
                    static const int ws[8] = { 0, 2, 4, 5, 7, 9, 11, 12 };
                    static const int bs[8] = { -1, 1, 3, -1, 6, 8, 10, -1 };
                    int semi = -1;
                    if (y < 136) {                     // zona de teclas negras
                        for (int b = 1; b <= 6; b++) {
                            int bx = 32 * b;
                            if (bs[b] >= 0 && x > bx - 8 && x < bx + 8) { semi = bs[b]; break; }
                        }
                    }
                    if (semi < 0) {
                        int wi = x / 32;
                        if (wi > 7) wi = 7;
                        semi = ws[wi];
                    }
                    noteOn(12 * (synOct + 1) + semi);
                    played = true;
                }
            }
            if (!played) noteOff();

            if (synGate != lastGate || synNote != lastNote) {
                lastGate = synGate;
                lastNote = synNote;
                dirty = true;
            }
        }

        swiWaitForVBlank();
        frame++;

        if (page == 0) {
            if (dirty) redrawFx();
        } else if (page == 1) {
            if (dirty || (transport && (frame % 6) == 0)) redrawLoop();
        } else {
            if (needStatic) {
                drawKeyboard();
                needStatic = false;
                dirty = true;
            }
            if (dirty || (transport && (frame % 6) == 0)) redrawSynth();
        }
    }
    return 0;
}
