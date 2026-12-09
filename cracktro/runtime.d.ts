/** Public API of the classic-script cracktro runtime. */
interface Window {
  CracktroReading?: CracktroDeck.ReadingIndex;
}

declare namespace CracktroDeck {
  type Child = Node | string | number | null | undefined | Child[];

  type ReadingBlock =
    | { type: "text" | "code"; text: string }
    | { type: "table"; caption: string; columns: string[]; rows: (string | number)[][] };
  interface ReadingSlide {
    summary?: string;
    blocks?: ReadingBlock[];
  }
  type ReadingIndex = Record<string, ReadingSlide & { heading: string; needsDetail?: boolean; captions?: string[] }>;

  interface Slide {
    group: string;
    el: HTMLElement & { _lt?: ReturnType<typeof setTimeout> };
    /** Stable `#id` link; defaults to a slug of the heading (set it to keep a link after renaming). */
    id?: string;
    notes?: string;
    /** Public, static equivalent for the reading view. Derive tables and text from the data used on stage. */
    reading?: ReadingSlide;
    experimental?: string;
    /**
     * A Show evidence button the runtime pins top right (below a badge).
     * @deprecated Attach evidence to the flow node that represents its source (`aw.agent`, a person or `aw.box` `evidence`), or place `evidence(cfg)` beside the claim. Still rendered; `create` warns.
     */
    evidence?: Evidence;
    key?: string;
    under?: string;
    /** Built-in techno bed level, 0..1 (tempo 128 → 146 BPM and layers); it rolls across slides until one without it. */
    techno?: number;
    enter?(direction: number): void;
    tick?(time: number): void;
    onNext?(): boolean | void;
    onPrev?(): boolean | void;
    onKey?(event: KeyboardEvent): boolean | void;
    /** In-slide steps for the toolbar indicator: `[done, total]`, the → presses the slide consumes from its start and how many have run. Keep `done < total` exactly while `onNext()` would return true; a slide without it shows no indicator. */
    steps?(): [number, number];
    /** Milliseconds a timed slide's autoplay still runs before its next step is due (0 when it rests); settlement, screenshot/video export and embeds wait for a finite positive value to finish, while a manual Next still skips ahead. */
    remaining?(): number;
    /** Shows a looping or clock-driven slide's finished frame for a still (PDF export), its tick paused until it leaves; without it the clock runs a minute ahead. */
    still?(): void;
    header?: boolean;
    parent?: Slide;
    kids?: Slide[];
    band?: number;
    step?: number;
    red?: boolean;
    /** Runtime-owned drawing layer and its shapes (ZoomIt-style ink), created on first use. */
    inkEl?: SVGSVGElement;
    ink?: SVGElement[];
  }

  interface Theme {
    base: number[];
    pal: string[];
    grid: number[];
    ang: number;
    /** Grid cell in px at the design size, at least 12. */
    cell: number;
    accent: string[];
    prog: number[];
    music?: string;
    red?: boolean;
    /** A light band: dark text and chrome on a pale canvas. Defaults to the deck's `scheme`; skins never change it. In light mode a band authored dark is shown light anyway (see `Config.lightThemes`). */
    light?: boolean;
    /** How the glow blobs meet the canvas: "lighter" adds light (dark canvases), "multiply" tints (light canvases). Default "lighter", or "multiply" under scheme "light". */
    blend?: "lighter" | "multiply";
    /** Background pattern drawn on the grid lattice; default "grid". */
    pattern?: "grid" | "lines" | "dots" | "cross" | "none";
    /** Multiplier for the drifting glow blobs' strength (0 hides them); default 1. */
    glow?: number;
    /** Multiplier for the glow blobs' drift speed (0 holds them still); default 1. */
    drift?: number;
    /** Keys no skin may override (skin.band, skin.light/dark and skin.bands[group] are applied beneath them); a fixed `base` also snaps the background instead of easing it. */
    fixed?: (keyof Theme)[];
    /** Red-wash stops [inner, mid, outer, shade?, edge?]: inner/mid/outer #rrggbb (else the default red wash is kept); shade and edge #rrggbb[aa], defaulting to mid and outer with alpha. */
    wash?: string[];
  }

  /** One @font-face rule; `src` is a URL, or raw CSS when it contains url(...) or local(...). */
  interface FontFace {
    family: string;
    src: string;
    weight?: string | number;
    stretch?: string;
    style?: string;
    range?: string;
    /** font-display; default "swap". */
    display?: string;
  }

  /** Deck typography: families and the width axis become :root tokens (--sans, --display, --mono, --wdth); the rest styles body. */
  interface Typography {
    /** Body family list (--sans). */
    sans?: string;
    /** Headings, letter titles and large figures (--display); defaults to var(--sans). */
    display?: string;
    /** Code and labels (--mono). */
    mono?: string;
    /** "wdth" variation axis value (--wdth). */
    width?: number | string;
    weight?: number | string;
    /** letter-spacing */
    tracking?: string;
    /** font-feature-settings */
    features?: string;
    /** font-size-adjust */
    adjust?: number | string;
    /** Appended to the deck's faces when a skin sets them. */
    faces?: FontFace[];
  }

  /** Sound style a skin passes to Sound.theme. */
  interface SoundStyle {
    /** Oscillator type for tone and pad voices. */
    wave?: OscillatorType;
    /** Oscillator type for bell partials. */
    bell?: OscillatorType;
    /** Detune multiplier (0 = pure). */
    detune?: number;
    /** Semitones added to the band music. */
    transpose?: number;
    /** A synth `music` key played on every band, or false for the slide whoosh only. */
    music?: string | false;
    /** Echo (delay feedback and wet) multiplier. */
    echo?: number;
    /** Master volume multiplier. */
    volume?: number;
    /** Button-click feedback volume multiplier (default 1, already subtle); 0 or false silences it. */
    ui?: number | false;
  }

  /** A data-only look (T, ?skin=<name>): theme overlays in order band < dark or light (by the band's own flag) < bands[group]; `light` itself never changes. In light mode a band authored dark takes its derived light theme, then `light`. A dual skin sets both `dark` and `light`; omit `light` to derive it. */
  interface Skin {
    title?: string;
    /** "light" forces light mode while the skin is active, in any deck scheme (e.g. a projector or print look). */
    scheme?: "light";
    /** One line shown in the switch toast and the share dialog. */
    summary?: string;
    band?: Partial<Theme>;
    dark?: Partial<Theme>;
    light?: Partial<Theme>;
    bands?: Record<string, Partial<Theme>>;
    /** CSS custom properties set on <html>: chrome tokens --ui-accent, --ui-bg, --ui-line, --ui-fg, --ui-hi, --ui-dot, or any deck token. In light mode a dark deck's colours here are mirrored, unless the skin forces light. */
    tokens?: Record<string, string | number>;
    /** Tokens for light mode, over the (mirrored) `tokens`. */
    lightTokens?: Record<string, string | number>;
    type?: Typography;
    sound?: SoundStyle;
    /** First-paint loader overrides for this skin: --ld-bg, --ld-fg, --ld-muted, --ld-accent, --ld-track, --ld-font, --ld-size. */
    loader?: LoaderTokens;
  }

  /** index.html #cracktro-loader CSS variables (--ld-*). */
  type LoaderTokens = Record<`--ld-${string}`, string>;

  interface Loader {
    /** Fade-out in ms after the first frame (default 400; 0 under reduced motion). */
    fade?: number;
    /** Minimum time in ms since navigation start that the loader stays up (default 0). */
    hold?: number;
    /** --ld-* overrides for every skin; a skin's `loader` overlays them. */
    tokens?: LoaderTokens;
  }

  interface Sound {
    readonly muted: boolean;
    toggle(): boolean;
    cut(): void;
    /** Built-in Berlin techno bed (CracktroDeck.synth): level 0..1 sets tempo and layers, 0 fades it out; silent while muted or under a skin with `music: false`. */
    techno(level: number): void;
    slide(direction: number, music: string | undefined, shift: number): void;
    touch(): void;
    step(direction: number): void;
    /** Optional: create or resume the audio context; kiosk mode calls it from the starting gesture while sound is on. */
    unlock?(): unknown;
    /** Optional: button-click feedback; create() calls it after a trusted click on a control that made no other sound. */
    ui?(kind?: SynthUiKind): void;
    /** Optional: count of sounds requested so far; create() compares it around a click so feedback never doubles. */
    readonly played?: number;
    /** Optional: apply the active skin's sound style; called on load and on every skin change. */
    theme?(style: SoundStyle): void;
    /** Optional: the break timer's sounds; `tick(n, at)` schedules beat `n` `at` seconds ahead, `ring()` sounds at zero. */
    clock?: { tick?(n: number, at?: number): void; ring?(): void };
    /** Optional: a short chime; the break timer falls back to it when `clock.ring` is missing. */
    notify?(human?: boolean): void;
  }

  /** One declarative note for CracktroDeck.synth, `at` seconds after the sound starts. */
  interface SynthEvent {
    /** tone: two detuned oscillators through a closing filter; bell: four inharmonic partials; pad: a slow filtered chord; osc: one oscillator with an optional pitch slide; click: a short noise tick. */
    voice: "tone" | "bell" | "pad" | "osc" | "click";
    /** Seconds after the start; default 0. */
    at?: number;
    /** MIDI note number (69 = A4), or a list: together, or `every` seconds apart (a pad always plays a list as one chord). tone, bell and pad follow the band's `prog` shift and the skin's transpose. */
    note?: number | number[];
    /** Seconds between the notes of a list (an arpeggio); default 0. */
    every?: number;
    /** Length in seconds. */
    dur?: number;
    /** Peak gain, about 0.01 (quiet) to 0.2 (loud). */
    vol?: number;
    /** Oscillator type (a skin's `wave` overrides it for tone and pad). */
    type?: OscillatorType;
    /** tone and pad: lowpass cutoff in Hz. */
    cutoff?: number;
    /** tone: detune spread in cents. */
    detune?: number;
    /** osc and click: frequency in Hz (osc may use `note` instead). */
    hz?: number;
    /** osc: end frequency in Hz of a slide over `dur`, or `toNote` as a MIDI note. */
    to?: number;
    toNote?: number;
    /** osc: attack in seconds. */
    attack?: number;
    /** click: bandpass Q. */
    q?: number;
    /** Stereo position -1 (left) to 1 (right). */
    pan?: number;
    /** Skip the echo (the dry bus that outlives slide changes); for timers and alarms. */
    dry?: boolean;
  }

  /** A sound body: an event list, or a function scheduling voices at audio time `t` with the method's arguments. */
  type SynthBody = SynthEvent[] | ((t: number, ...args: any[]) => void);

  /** A named in-slide sound (`sfx.<name>(...args)`). */
  type SynthSound =
    | SynthBody
    | {
        events?: SynthEvent[];
        play?: (t: number, ...args: any[]) => void;
        /** Drop a call closer than this many seconds to the last one played (rapid demo events). */
        gap?: number;
        /** Play even after the 15-second in-slide cue window (break-timer and alarm sounds). */
        always?: boolean;
      };

  /** Button feedback kinds: a press, or a toggle (aria-pressed, aria-checked, checkbox) turned on or off. */
  type SynthUiKind = "press" | "on" | "off";

  /** Declaration for CracktroDeck.synth. */
  interface SynthDef {
    /** Band music by name (Theme.music), played on each slide change after the whoosh. */
    music?: Record<string, SynthBody>;
    /** In-slide sounds, each exposed as a method on the returned Sound. */
    sounds?: Record<string, SynthSound>;
    /** Muted until the viewer presses M (when no choice is saved); default false. */
    muted?: boolean;
    /** localStorage key for the mute choice, keyed with the repo path like every saved preference ("aw-mute@/repo/"); default "aw-mute". */
    storage?: string;
    /** Set false to drop the slide-change whoosh. */
    whoosh?: boolean;
    /** Button-click feedback per kind (event lists or `(t, kind)` functions, played on the ui bus; a missing kind uses `press`), or false for none. Default: a soft tick, toggles blip up or down. */
    ui?: false | Partial<Record<SynthUiKind, SynthBody>>;
    /** Set false to drop the built-in break-timer sounds (`clock.tick`, a tick-tock every second, and `clock.ring`, a chime at zero); `extend` may replace them. */
    clock?: false;
    /** Extra or replacement methods (e.g. `clock`, or a custom `techno` bed) built from the voice kit. */
    extend?(kit: SynthKit, sound: Sound): Record<string, any>;
  }

  /** Voices and buses for synth functions; `ac`, `out`, `master` and `dry` are null until the first unmuted sound. */
  interface SynthKit {
    readonly ac: AudioContext | null;
    /** The current slide's bus (faded by every slide change). */
    readonly out: GainNode | null;
    /** Persistent bus into the echo and compressor. */
    readonly master: GainNode | null;
    /** Persistent echo-free bus. */
    readonly dry: GainNode | null;
    /** Button-feedback bus into `dry`, scaled by the skin's `ui` and `volume`. */
    readonly ui: GainNode | null;
    /** The active skin's sound style. */
    readonly style: SoundStyle;
    readonly muted: boolean;
    /** Create or resume the audio context; null without WebAudio. */
    init(): AudioContext | null;
    /** MIDI note to Hz. */
    hz(note: number): number;
    env(gain: GainNode, t: number, attack: number, peak: number, release: number): void;
    noise(): AudioBuffer;
    tone(note: number, t: number, opts?: { type?: OscillatorType; dur?: number; vol?: number; cutoff?: number; detune?: number; dest?: AudioNode }): void;
    bell(note: number, t: number, vol?: number, dur?: number, dest?: AudioNode): void;
    osc(type: OscillatorType, hz: number, t: number, dur: number, vol: number, opts?: { f1?: number; dest?: AudioNode; a?: number }): void;
    click(t: number, hz?: number, vol?: number, q?: number, dest?: AudioNode): void;
    pad(notes: number[], t: number, dur: number, vol?: number, type?: OscillatorType, cutoff?: number, dest?: AudioNode): void;
    /** A stereo panner into the slide bus. */
    pan(position: number): AudioNode;
    whoosh(t: number, direction: number): void;
    /** Run `fn(t)` now unless muted. */
    play(fn: (t: number) => void): void;
    /** Like play, but only within 15 seconds of the last slide change or step. */
    cue(fn: (t: number) => void): void;
    /** Schedule an event list at `t`. */
    schedule(events: SynthEvent[], t: number): void;
  }

  interface RevealOptions {
    /** Called with the current step and the total after every change (construction, reset/enter, next, prev): sync step-driven state such as an aria-label or a visualization here instead of wrapping each hook. */
    onStep?(step: number, total: number): void;
  }

  /** Opt-in per-step emphasis; no timers or navigation listeners. */
  interface Reveal {
    /** Reset to step 0 (default), or to the end for a negative direction. */
    reset(dir?: number): void;
    /** Same as reset; wire to the slide's enter hook. */
    enter(dir?: number): void;
    steps(): [number, number];
    onNext(): boolean;
    onPrev(): boolean;
  }

  interface ConnectOptions {
    /** Edge-centre straight segments by default; curve uses a cubic Bezier. */
    shape?: "straight" | "curve";
    /** Number of visible connections, in pair order. Omit to show all. */
    step?: number;
  }

  interface Connections {
    /** Decorative, pointer-transparent SVG overlay; style with .cr-connect and .cr-connect-line. */
    readonly el: SVGSVGElement;
    /** Show the first n connections; retained across redraw, stop and start. */
    step(n: number): void;
    /** Re-measure after position-only layout changes or transforms. */
    redraw(): void;
    /** Resume observers and animation, and redraw (already started on creation). */
    start(): void;
    /** Pause animation and disconnect observers/listeners without removing the overlay. */
    stop(): void;
    /** Stop and remove the overlay. Idempotent; this handle cannot restart. */
    destroy(): void;
  }

  interface Services {
    h: API["h"];
    letters: API["letters"];
    resetIndex: API["resetIndex"];
    reveal: API["reveal"];
    kbd: API["kbd"];
    keys: API["keys"];
    head: API["head"];
    card: API["card"];
    font: API["font"];
    sound: Sound;
    current(): Slide | undefined;
    /** Opt-in connectors for flex/grid HTML cards; endpoints must be descendants of container. */
    connect(container: HTMLElement, pairs: readonly (readonly [HTMLElement, HTMLElement])[], options?: ConnectOptions): Connections;
  }

  /** A predefined filtered view of the deck (`#<slide-id>&tour=<name>`): whole bands by group plus single slides by id. */
  interface Tour {
    title?: string;
    /** One-line description shown under the title in the slide map. */
    summary?: string;
    bands?: string[];
    slides?: string[];
  }

  /** One slide in its own file (deck/<id>.js), registered with `CracktroDeck.slide` before deck.js calls `create`. */
  interface SlideModule {
    /** Stable slide id; `build` may omit it, but a different id throws. */
    id: string;
    /** This slide's CSS, appended after `config.css`. */
    css?: string;
    /** Builds the slide from the services, extended by `config.kit`. */
    build(services: Services & Record<string, any>): Slide;
  }

  interface Config {
    /** Slides, or a factory receiving the services (extended by `kit`). Omit to build the `CracktroDeck.slide` modules in registration order. */
    slides?: Slide[] | ((services: Services & Record<string, any>) => Slide[]);
    /** Deck-wide helpers and data merged into the services passed to slide builders. */
    kit?: (services: Services) => Record<string, any>;
    /**
     * The deck's colour scheme: "auto" (default; see below), "dark" (ignores prefers-color-scheme), "light" (forced light mode: bands start from a pale canvas, dark pattern,
     * multiplied glows and Primer light accents) or "auto" (the default: authored dark; light mode while the viewer prefers light, following changes live; the slide map's Light mode switch overrides it, remembered as aw-scheme until the system preference changes). Any other
     * value throws. In light mode every band is light: one authored dark takes `lightThemes[group]` over a derived light theme, and the deck's CSS colours,
     * inline colours and SVG colour attributes in its slides are mirrored automatically (rules the author scopes to `.light` and `light-dark()` values are
     * kept). `<html data-scheme>`, `controller.scheme()` and the window event `cracktro:scheme` report the mode.
     */
    scheme?: "dark" | "light" | "auto";
    themes?: Record<string, Partial<Theme>>;
    /** Light-mode overrides for bands authored dark, over the light theme derived from each band's dark one. */
    lightThemes?: Record<string, Partial<Theme>>;
    /** Band title, subtitle and optional header slide id (defaults to the group). */
    bands?: Record<string, [title: string, subtitle: string, id?: string]>;
    solo?: Record<string, string>;
    prototypes?: Record<string, string>;
    tours?: Record<string, Tour>;
    /** Deck typography (see Typography); a skin's `type` overlays it. */
    type?: Typography;
    /** CSS custom properties set on <html> for every skin; a skin's `tokens` overlay them. Light mode mirrors a dark or auto deck's colours here. */
    tokens?: Record<string, string | number>;
    /** Tokens for light mode, over the (mirrored) `tokens`; a skin's `lightTokens` overlay them. */
    lightTokens?: Record<string, string | number>;
    /** Named looks cycled with T / Shift+T, linked with `skin=<name>` and remembered in localStorage (aw-skin, keyed with the repo path). */
    skins?: Record<string, Skin>;
    /** Default skin name; defaults to the first in `skins`. */
    skin?: string;
    /** index.html's first-paint loader: false removes it at once; skin colours are saved in localStorage aw-loader. */
    loader?: false | Loader;
    last?: string | null;
    sound?: Sound;
    /** Milliseconds each slide stays up in kiosk mode (K) after its in-slide steps, which kiosk plays one every quarter interval; default 15000, minimum 1000. */
    kioskInterval?: number;
    /** Closed captions (C, CC) in kiosk mode: `scripts` maps a slide id to two speakers' alternating lines, captioned as roll-up speech-to-text; slides without one read their heading and slides.md summary. */
    captions?: { scripts?: Record<string, string[]>; reading?: ReadingIndex };
    /** Recorded voice track (V) for kiosk mode: per slide id, [caption hash, duration s] of its file `<base><id>.webm` (base "voice/"); a file plays only while the FNV-1a hash of the slide's caption lines matches, else speech synthesis reads them. Generated by .github/skills/cracktro/tts/voice.mjs. */
    voice?: { version?: number; config?: string; base?: string; slides: Record<string, [hash: string, duration: number]> };
    /** Optional full-screen workflow wizard (wizard.js); adds a dock button and the W key. */
    wizard?: { title?: string; key?: string; open(o?: { sound?: Sound }): void; isOpen(): boolean; close?(): void };
    css?: string;
    width?: number;
    height?: number;
    /** Force desktop CSS layout in narrow panes: accessible width/height-px and orientation media queries use the configured design size. `?viewport=1920x1080` supplies an alternate media viewport, never alternate design coordinates. Also updates mobile viewport metadata. Defaults, JavaScript matchMedia and cross-origin stylesheets are otherwise unchanged. */
    forceDesktop?: boolean;
  }

  interface Row {
    group: string;
    items: Slide[];
    first: number;
    start: number;
    header?: Slide;
  }

  /** A slide's recorded voice clip against its caption lines: `synced` (hash matches), `stale` (captions changed since recording), `missing` (no clip), `unverified` (clip present but captions not loaded, e.g. a bare static server without the generated captions.js). */
  type VoiceStatus = "synced" | "stale" | "missing" | "unverified";

  /** One row of {@link Controller.list}, in navigation order. */
  interface SlideInfo {
    /** 0-based position; `go(index)` opens it. */
    index: number;
    /** Stable `#id` link. */
    id: string;
    /** The heading as one readable line. */
    heading: string;
    group: string;
    /** Id of the column head this example hangs under, or `null`. */
    parent: string | null;
    /** True for a generated band header. */
    header: boolean;
    voice: VoiceStatus;
  }

  /** Deck-wide voice track check from {@link Controller.voiceSync}; each list holds slide ids. */
  interface VoiceReport {
    /** True when every slide is `synced` and the table has no orphans. */
    ok: boolean;
    /** Whether caption lines were loaded (`captions`); without them clips cannot be verified. */
    captions: boolean;
    /** Whether this browser can play the recorded track (WebM/Opus). */
    playable: boolean;
    synced: string[];
    stale: string[];
    missing: string[];
    unverified: string[];
    /** Voice table ids that match no slide (renamed or removed slides). */
    orphans: string[];
  }

  interface Controller {
    slides: Slide[];
    rows: Row[];
    /** Every slide, band headers included, in navigation order, with its id, heading and voice status. */
    list(): SlideInfo[];
    /** Check the recorded voice track (`voice`) against the caption lines (`captions`) for every slide, without playing audio. */
    voiceSync(): VoiceReport;
    /** Navigate normally, or replay from the forward initial entrance with `restart: true` (also when already current). Useful for complete screenshot step walks in any id order. */
    go(index: number, options?: { restart?: boolean }): void;
    next(): void;
    prev(): void;
    band(direction: number): void;
    current(): number;
    /** Read or change the local display mode. Embeds and the presenter window always use the stage. */
    setView(mode?: "stage" | "reading"): "stage" | "reading";
    /** Current slide/step and whether finite transitions have finished. Infinite animation and slide clocks are not frozen. */
    state(): SettledState;
    /** Resolve after loader removal, fonts, current-slide images, finite positive remaining() and finite slide/navigation-chrome animations finish, then two quiet frames. Default timeout 10000ms; rejects on timeout. Also dispatched on window as `cracktro:settled`, with this state in CustomEvent.detail. */
    whenSettled(options?: { timeout?: number }): Promise<SettledState>;
    /** Like Right/Left: consume an in-slide step first, else move slides. Returns true only if a slide hook consumed the step. Unlike next()/prev(), this does not skip in-slide steps. */
    step(direction?: number): boolean;
    /** Start a configured tour at its first slide, or show every slide again with `null`. */
    tour(name: string | null): void;
    tours(): string[];
    /** A configured tour's slide ids in deck order, without starting it (throws on an unknown or empty tour). */
    tourSlides(name: string): string[];
    /** Read the active skin, or switch to one (throws on an unknown name) and return it. */
    skin(name?: string): string;
    skins(): string[];
    /**
     * The colour mode in effect: "light" under scheme "light", scheme "auto" while the viewer prefers (or picks) light, or a skin with scheme "light"; else
     * "dark". Under scheme "auto", `scheme("light")` or `scheme("dark")` picks a mode like the slide map's switch and `scheme(null)` follows the system again;
     * other schemes ignore the argument. Returns the mode now in effect.
     */
    scheme(mode?: "dark" | "light" | null): "dark" | "light";
    font: API["font"];
    /** Start (`true`), stop (`false`) or toggle kiosk mode; returns whether it is on. Fullscreen needs a user gesture, so a scripted start rotates in the window. */
    kiosk(on?: boolean): boolean;
    /** Start (`true`), stop (`false`) or toggle closed captioning (CC); starting it starts kiosk mode, stopping kiosk mode stops it. Returns whether it is on. */
    captions(on?: boolean): boolean;
    /** Start (`true`), stop (`false`) or toggle the voice (V): the recorded voice track (`voice`) or browser speech synthesis reads the caption lines aloud; starting it starts kiosk mode, stopping kiosk mode stops it. Always `false` where the browser can play neither. Returns whether it is on. */
    voice(on?: boolean): boolean;
    /** Turn animations on (`true`), off (`false`) or toggle them (Q); the choice is remembered. Off applies the deck's reduced-motion rules and finishes CSS animations and transitions at once. Returns whether animations are on. */
    motion(on?: boolean): boolean;
  }

  interface SettledState {
    index: number;
    id: string;
    /** `[done, total]`, or null for a slide without reported steps. */
    steps: [number, number] | null;
    /** Increments when navigation or an observed step starts changing. */
    revision: number;
    settled: boolean;
  }

  /** A phone dialog for `phone(cfg)`: one user message in a full-screen phone (GitHub app chat), e.g. the prompt that started a workflow. */
  interface Phone {
    /** Bold title in the phone's navigation bar, e.g. a workflow or chat name. */
    title: string;
    /** Muted text after the title, e.g. `Copilot session`. */
    subtitle?: string;
    /** Monospace chip leading the message, e.g. a slash command. */
    chip?: string;
    /** The user message, shown verbatim (newlines kept) in a scrollable chat bubble. */
    message: string;
    /** An optional answer under the message: `avatar` (default `✦`), `name` (default `Copilot`) and `text`. */
    reply?: { name?: string; text: string; avatar?: string };
    /** Accessible name of the dialog and its chat region (default `Message`). */
    label?: string;
    /** Status bar clock (default `9:41`). */
    time?: string;
  }

  /** The workflow source excerpt nested under a generated item ("Generated by"): pinned like a `yaml` or `markdown` excerpt. */
  interface EvidenceSource {
    kind: "yaml" | "markdown";
    /** Source path, e.g. `.github/workflows/example.md`. */
    file?: string;
    lines: string[];
    first: number;
    mark?: number[];
    /** One sentence on what the marked source lines make the workflow do. */
    note?: string;
    /** Code-view blob permalink at a full commit SHA (`?plain=1`) whose `#L<first>-L<last>` anchor matches the excerpt. */
    href: string;
  }

  /** A bundled excerpt for the Show evidence panel; `evidence(cfg)` validates it and returns the slide's trigger button. */
  interface Evidence {
    /** `yaml` (a workflow or config excerpt), `markdown` (a prompt, agent or docs excerpt), a generated item a workflow posted (`issue`, `pull` pull request, `comment` issue or pull request comment, `review` pull request review comment, `discussion` discussion or discussion comment), `diff` (a pull request diff) or `run` (a recorded run log); sets the panel label. `yaml` and `markdown` must link their exact lines at a pinned commit in code view; a generated item links the item itself: `issues/<n>`, `pull/<n>`, `issues|pull/<n>#issuecomment-<id>`, `pull/<n>#discussion_r<id>`, `discussions/<n>[#discussioncomment-<id>]`. */
    kind: "yaml" | "markdown" | "issue" | "pull" | "comment" | "review" | "discussion" | "diff" | "run";
    /** The panel heading. */
    title: string;
    /** Source shown under the heading, e.g. `.github/workflows/example.md` or `Issue #123 body`. */
    file?: string;
    /** The excerpt, one string per source line, bundled in the deck so opening the panel makes no network request. A generated item's lines render as light Markdown. */
    lines: string[];
    /** 1-based source line number of `lines[0]`. */
    first: number;
    /** Source line numbers to highlight (each within the excerpt). */
    mark?: number[];
    /** One sentence tying the highlighted lines to the slide's claim. */
    note?: string;
    /** https link to the source; a generated item's own URL, or for `yaml` and `markdown` a code-view blob permalink at a full commit SHA (`?plain=1`) whose `#L<first>-L<last>` anchor matches the excerpt. */
    href: string;
    /** Generated items only: the outcome the item led to, e.g. `Closed as completed`, `Merged`, `Resolved`, `Answered`. */
    outcome?: string;
    /** Generated items only: the workflow excerpt that produced the item. */
    source?: EvidenceSource;
  }

  /** An agentic engine with a mark in `CracktroDeck.aw` (gh-aw engine ids; `agy` is Antigravity). */
  type Engine = "codex" | "claude" | "copilot" | "pi" | "agy";
  /** Exact keys of `aw.icons`; unsupported names throw rather than drawing a fallback. */
  type AwIconName =
    | "copilot" | "claude" | "codex" | "pi" | "agy"
    | "tag" | "comment" | "pr" | "issue" | "repo" | "discussion" | "tasklist"
    | "stopwatch" | "merge" | "person" | "calendar" | "key" | "lock" | "repoLocked"
    | "github" | "globe" | "package" | "xCircle" | "shieldCheck" | "file" | "star"
    | "branch" | "check";

  /** Engine brand colours: disc fill (`bg`), mark on the disc (`fg`), optional disc ring, bare mark on the dark canvas (`mark`). */
  interface Brand {
    bg: string;
    fg: string;
    ring?: string;
    mark?: string;
  }

  /** The only people a deck shows: the GitHub mascots. */
  type Mascot = "mona" | "ducky";

  /** Common placement of an `aw` node, in the SVG's user units: `x`,`y` is the node centre; a pill extends right of it. */
  interface AwNode {
    /** Element id on the node group (`.fm-task` or `.fm-out`); slides light it with `.on` and `--c`. */
    id?: string;
    x: number;
    y: number;
    /** Extra classes on the node group. */
    cls?: string;
    /** Makes the node a button: click, Enter or Space opens the Show evidence panel, headed by a copy of the node, with this title and explanation of the concept. A halo lights on hover and focus. */
    tooltip?: AwTooltip;
    /** Attaches evidence to the node that represents it: click, Enter or Space opens the Show evidence panel for this excerpt (validated like `evidence(cfg)`). Use instead of `tooltip`, not with it. */
    evidence?: Evidence;
  }

  /** Author-written explanation a flow node opens in the Show evidence panel. Both fields are plain text. */
  interface AwTooltip {
    /** Panel heading and the node's accessible name (`About <title>`). */
    title: string;
    /** Body text; newlines are kept. */
    text: string;
  }

  interface AwAgent extends AwNode {
    /** Pill width; omit for a bare disc. */
    w?: number;
    /** SVG markup; defaults to the engine name. */
    label?: string;
    /** Default `copilot`. */
    engine?: Engine;
  }

  interface AwBadge {
    x: number;
    y: number;
    /** Disc radius (default 34). */
    r?: number;
    /** Disc colours (default `copilot`). */
    engine?: Engine;
    /** Mark (default the engine's own); any `icons` name. */
    icon?: string;
    /** Mark size (default `r + 4`). */
    size?: number;
    /** Mark offset below the centre (default 1 for the engine mark, else 0). */
    dy?: number;
    /** Mark fill (default the engine foreground for its mark, else `#f0f6fc`). */
    fill?: string;
  }

  interface AwPerson extends AwNode {
    /** Pill width (default 200); 0 for a bare avatar. */
    w?: number;
    /** SVG markup; defaults to the role (Developer, Maintainer, Community). */
    label?: string;
    /** `developer` and `maintainer`: mona, blue ring; `community`: ducky, green ring. */
    role?: "developer" | "maintainer" | "community";
    /** Overrides the role's mascot; throws on anything else. */
    avatar?: Mascot;
    /** Id of a circular clipPath in the same SVG (see `avatarClip`); omitted, the node embeds its own. */
    clip?: string;
  }

  /** A swimlane title: `[x0, x1, title]` (title markup centred between x0 and x1). */
  type AwLane = readonly [x0: number, x1: number, title: string];

  /** A flow edge: `[id, d, class, label, lx, ly, anchor?, labelClass?]`; label markup, a list of lines, or null for none. */
  type AwEdge = readonly [id: string, d: string, cls: string, label?: string | readonly string[] | null, lx?: number, ly?: number, anchor?: "start" | "middle" | "end", labelClass?: string];

  interface AwEdgeOptions {
    /** Arrowhead prefix (see `arrows`): classes starting with `p` end in `<prefix>P`, others in `<prefix>B`. */
    prefix?: string;
    /** Marker id for an edge, or "" for none; overrides `prefix`. */
    marker?(cls: string, id: string): string;
    /** Element id for an edge id (default: unchanged). */
    id?(id: string): string;
  }

  /** A process step: `[edgeId, nodeId(s), ms?]`; a null edge (or one named in `stages`) is a stage, not a move. */
  type AwStep = readonly [edge: string | null, node: string | readonly string[], ms?: number];

  interface AwProcessOptions {
    /** The flow's root; ids resolve inside it. */
    svg: Element;
    seq: readonly AwStep[];
    /** Ms before the first step (default 900). */
    start?: number;
    /** Default step length in ms (default 1000). */
    step?: number;
    /** Ms after the last step before the next cycle (default 1200). */
    hold?: number;
    /** Node(s) lit at the start of every cycle. */
    first?: string | readonly string[];
    /** Lane index by resolved node id; lighting the node lights `<lanePrefix><index>`. */
    lane?: Readonly<Record<string, number | string>>;
    lanePrefix?: string;
    /** Classes cleared from the flow each cycle (default `on`, `hot`). */
    clear?: readonly string[];
    /** Stage drawers by edge id: `fn(f, k, cycle)` with `f` 0..1 through the step. */
    stages?: Readonly<Record<string, (f: number, k: number, cycle: number) => void>>;
    /** Fraction of a step the dot takes to arrive (default 0.8). */
    arrive?: number;
    /** The token (default the first `.fm-dot`). */
    dot?: SVGElement;
    /** Maps edge and node ids per cycle (for flows that vary by cycle). */
    resolve?(id: string, cycle: number): string;
    /** Dot colour for an edge (default blue for class `b`, else purple). */
    colour?(path: SVGGeometryElement): string;
    /** Sound for step `k` (0 when the dot appears). */
    pop?(k: number): void;
    /** Reduced motion: draws the final state once instead of animating. */
    still?(): void;
    onFrame?(elapsed: number, cycle: number): void;
    onCycle?(cycle: number): void;
    /** Before the first step and after the last (`done` true). */
    onRest?(done: boolean, cycle: number): void;
    onMove?(k: number, f: number, arrived: boolean, cycle: number): void;
    /** Once per step, when the dot reaches its node. */
    onArrive?(k: number, node: string | readonly string[], cycle: number): void;
    onLight?(id: string, cycle: number): void;
  }

  interface AwProcess {
    /** Start of each step, ms into the cycle. */
    readonly at: readonly number[];
    /** End of the last step. */
    readonly end: number;
    /** Cycle length (end + hold). */
    readonly cycle: number;
    /** Call from the slide's `tick(t)`. */
    tick(t: number): void;
    /** Lights node(s) and their lanes. */
    light(nodes: string | readonly string[]): void;
    /** Call from the slide's `enter`: restarts at cycle 0. */
    reset(): void;
    readonly cycleIndex: number;
  }

  interface AwCuesOptions {
    svg: Element;
    /** The token (default the first `.fm-dot`). */
    dot?: SVGElement;
    /** Sound when a flight starts. */
    pop?(k: number): void;
  }

  /** A cue sheet: a slide's script schedules cues and dot flights for one cycle, then plays them each frame. */
  interface AwCues {
    at(ms: number, fn: () => void): void;
    /** Flies the dot along edge `id` from `ms` for `dur` ms in `colour`; the edge is `.hot` meanwhile and `pop(k)` sounds at take-off. */
    flight(ms: number, id: string, dur: number, colour: string, k?: number): void;
    /** Drops every cue and the dot's flight; returns the sheet for `const { at, flight } = cues.clear()`. */
    clear(): AwCues;
    /** Runs due cues and places the dot at `u` ms into the cycle. */
    play(u: number): void;
  }

  /** A live visual for a concept slide: an element, reset on enter and ticked each frame. */
  interface AwVisual {
    el: HTMLElement;
    reset?(): void;
    tick?(time: number): void;
  }

  /** A concept slide: a kicker, a neutral problem line, the green answer line(s) and one live visual, moving horizontally. */
  interface AwConceptOptions extends Partial<Omit<Slide, "el">> {
    group: string;
    kicker: string;
    problem: string;
    answer: string | readonly string[];
    /** `split` (default): copy left, a 770px visual square right; `center`: the visual between problem and answer. */
    layout?: "split" | "center";
    visual?: HTMLElement | AwVisual;
    /** A full-body mascot leaning in from the bottom left: an image path, or its size and lean (default 411x565, 14°). */
    mascot?: string | { href: string; width?: number; height?: number; rotate?: number };
    /** Extra classes on the slide section. */
    cls?: string;
  }

  interface AwTilesOptions {
    /** Board size (n×n, default 7). */
    n?: number;
    /** Glyphs: `aw.icons` names render as icons, anything else as mono text. */
    glyphs?: readonly string[];
    /** Swatch colours. */
    palette?: readonly string[];
    /** Chance a tile lands as a glyph (default 0.2) and a glyph tile is grey (default 0.3). */
    mix?: number;
    grey?: number;
    /** Tiles flipped every `every` ms (default 2 per 110 ms). */
    flips?: number;
    every?: number;
    /** Random source (default Math.random), for deterministic boards. */
    rand?(): number;
  }

  interface AwRaceOptions {
    /** The blue lane: one lap of `ms` lands one mark. */
    slow: { label: string; ms: number };
    /** The green lane: each lap of `ms` lands a mark, up to `max`. */
    fast: { label: string; ms: number };
    max?: number;
    /** Wait before the first lap (default 1100 ms) and pause after the slow lap (default 1600 ms). */
    delay?: number;
    rest?: number;
    /** Separator between the lanes (default "VS"). */
    sep?: string;
    /** Mark icon (default "merge"). */
    icon?: string;
    onSlow?(): void;
    /** Called with the fast lane's count after each fast mark. */
    onFast?(count: number): void;
  }

  /** How decks pick agent engines: `workflow` (default) uses each workflow's declared engine, `random` a seeded draw. Set by the layout's `engines` key (`<meta name="cracktro-engines">`). */
  type EnginesMode = "workflow" | "random";

  /** How decks draw people: `mascots` (default) as mona or ducky, `github` as @login with the GitHub avatar. Set by the layout's `people` key (`<meta name="cracktro-people">`). */
  type PeopleMode = "mascots" | "github";

  /** A person (or an engine agent) for `aw.who`, `aw.crew` and `aw.history` events. */
  interface AwWho {
    /** GitHub login; shown (with its avatar) only when the people mode is `github`. */
    login?: string;
    /** Sub-label, e.g. a role ("maintainer"). */
    role?: string;
    /** The mascot drawn in `mascots` mode (default: mona, ducky alternating by index). */
    mascot?: Mascot;
    /** Draw an engine agent instead of a person. */
    engine?: Engine;
  }

  /** A resolved face: what to draw and how to label it. */
  interface AwWhoFace {
    kind: "mascot" | "github" | "engine";
    label: string;
    sub: string;
    /** Image URL (empty for engines). */
    src: string;
    mascot?: Mascot;
    engine?: Engine;
  }

  interface AwCrewMember extends AwWho {
    /** Relative bubble size (default 1). */
    weight?: number;
    /** Ring colours (several draw a conic ring); default the group colour. */
    colors?: readonly string[];
  }

  interface AwCrewGroup {
    name: string;
    /** Box (or row tag) and default ring colour (default #4493f8). */
    color?: string;
    members: readonly AwCrewMember[];
    /** The group's lead, drawn as a chip under the group name (resolved through `aw.who`). */
    host?: AwWho;
    /** Caption above the host's label (default "Hosted by"). */
    hostLabel?: string;
    /** Clusters: bubble columns in the box (default half the members, at most 4), e.g. the member count for one row. */
    cols?: number;
  }

  interface AwCrewOptions {
    groups: readonly AwCrewGroup[];
    /** `clusters` (default): one tinted box per group, side by side; `rows`: one labelled row per group, top to bottom. */
    layout?: "clusters" | "rows";
    /** Clusters: consecutive one-person groups share a column, stacked (default false). */
    stack?: boolean;
    /** Key for member ring colours, drawn above the top right corner. */
    legend?: readonly { label: string; color: string }[];
    /** Size of the visual (default 1680x620), gap between group boxes (36) and the largest cell (210). */
    width?: number;
    height?: number;
    gap?: number;
    cell?: number;
    /** Seed of the entrance scatter and wobble phases. */
    seed?: number;
  }

  interface AwHistoryEvent {
    /** `YYYY-MM-DD` (UTC). */
    date: string;
    title: string;
    sub?: string;
    /** Accent of the card, stem and dot (default `#4493f8`). */
    color?: string;
    /** A milestone: larger card and dot. */
    big?: boolean;
    who?: AwWho;
  }

  interface AwHistoryOptions {
    events: readonly AwHistoryEvent[];
    /** Size (default 1920x700), axis y (height / 2), first event x (260) and stem lengths per lane level ([44, 196]). */
    width?: number;
    height?: number;
    axis?: number;
    start?: number;
    stems?: readonly number[];
    /** Gap between events: `minGap + sqrt(days) * scale`, at most `maxGap` (170, 30, 560). */
    minGap?: number;
    maxGap?: number;
    scale?: number;
    /** Autoplay speed in px/s (220) and where the playhead sits in the view (0.62 of the width). */
    speed?: number;
    lead?: number;
    /** Accessible label (default: every event's date and title). */
    label?: string;
    /** Called when the playhead reaches an event moving forward. */
    onEvent?(e: AwHistoryEvent, i: number): void;
    /** Called as the playhead moves: progress 0..1 and the date under it (ms since epoch, UTC day). */
    onProgress?(u: number, date: number): void;
  }

  /** A scrolling timeline the slide steps through: wire `onNext`/`onPrev`/`onKey` to `next`/`prev`/`key`. */
  interface AwHistory extends AwVisual {
    /** Number of stops (events plus the end). */
    readonly stops: number;
    /** Lands before the first event (`dir` 1) or at the end with every card shown (`dir` -1). */
    reset(dir?: number): void;
    tick(time: number): void;
    /** Glides to the next stop (or stops autoplay); false at the end. */
    next(): boolean;
    /** Glides back a stop; false at the start. */
    prev(): boolean;
    /** Toggles (or sets) autoplay at `speed`. */
    play(on?: boolean): void;
    /** A toggles autoplay, . jumps to the end (P, Home and End stay deck keys); true when handled. */
    key(e: KeyboardEvent): boolean;
    /** Index of the current stop (-1 before the first event). */
    at(): number;
    /** `[done, total]` for a slide's `steps()`: one step per stop; while playing, a step stays pending. */
    steps(): [number, number];
  }

  interface AwActivityOptions {
    /** First day, `YYYY-MM-DD` (UTC). */
    start: string;
    /** One non-negative count per consecutive day from `start`. */
    counts: readonly number[];
    /** Square size and gap (11, 3). */
    cell?: number;
    gap?: number;
    /** Five colours: empty, then quartile levels 1-4 of the non-zero days (GitHub's dark greens). */
    colors?: readonly string[];
    /** Caption under the grid, e.g. `Commits to main per day`, and the unit after the running total. */
    caption?: string;
    unit?: string;
    /** Accessible label (default: caption, total and date range). */
    label?: string;
  }

  /** A GitHub Insights-style contribution grid filled up to a date. */
  interface AwActivity extends AwVisual {
    /** Number of days. */
    readonly days: number;
    /** Fills the grid up to a date (ms since epoch or `YYYY-MM-DD`; before `start` empties it, omitted fills it all). */
    show(date?: number | string | null): void;
    /** Number of days shown. */
    shown(): number;
  }

  /**
   * `CracktroDeck.aw`: helpers for drawing GitHub Agentic Workflows. Builders return SVG markup strings for an
   * `<svg>`'s innerHTML (or `svg()`), styled by the runtime's base `fm-*` classes, which a deck's CSS may override.
   * Labels are inserted as markup: pass untrusted text through `esc`.
   */
  interface AW {
    /** Engines in seed order. */
    readonly engines: readonly Engine[];
    /** Display names by engine. */
    readonly names: Readonly<Record<Engine, string>>;
    readonly brands: Readonly<Record<Engine, Readonly<Brand>>>;
    /** Octicon and engine-mark path lists (24 grid, `merge` 16); `icon()` names. */
    readonly icons: Readonly<Record<AwIconName, readonly string[]>>;
    /** Avatar asset paths by mascot. */
    readonly avatars: Readonly<Record<Mascot, string>>;
    /** Escapes `& < > "` for use as a label. */
    esc(text: unknown): string;
    /** An engine's brand; unknown engines get Copilot's. */
    brand(engine: string): Brand;
    /** An engine's display name, else the id. */
    name(engine: string): string;
    /** `fill` (and ring `stroke`) attributes for an engine's disc. */
    disc(engine: string): string;
    /** Colour of the mark on an engine's disc. */
    fg(engine: string): string;
    /** Colour of an engine's bare mark on the dark canvas. */
    mark(engine: string): string;
    /** Inline style (`background`, `boxShadow`) for an HTML engine avatar. */
    avatarStyle(engine: string): { background: string; boxShadow: string };
    /** An engine picker; pass each call the workflow's declared engine. `workflow` mode returns it (copilot when omitted); `random` mode draws the next engine of a seeded sequence (default seed `0x6a77`, all engines). */
    pickEngine(seed?: number, list?: readonly string[]): (engine?: string) => string;
    /** The deck's engines mode, from `<meta name="cracktro-engines">`; anything but `random` is `workflow`. */
    enginesMode(): EnginesMode;
    /** Path grid of an icon (24, `merge` 16). */
    grid(name: AwIconName): number;
    /** An icon centred at `x`,`y`, `size` units square (default fill `#f0f6fc`; `null` or `""` inherits). Throws on an unknown icon. */
    icon(name: AwIconName, x: number, y: number, size: number, fill?: string | null): string;
    /** A standalone `<svg>` of an icon, for HTML. */
    iconSvg(name: AwIconName, fill?: string): string;
    /** An agent node: engine disc and mark, with an optional label pill. */
    agent(o: AwAgent): string;
    /** An engine disc with a centred mark (the agent node without group or pill), e.g. a Copilot avatar or a workflow icon. */
    badge(o: AwBadge): string;
    /** A person node: mascot avatar in a ring, with a role pill. Throws on an unknown role or a non-mascot avatar. */
    person(o: AwPerson): string;
    developer(o: Omit<AwPerson, "role">): string;
    maintainer(o: Omit<AwPerson, "role">): string;
    /** A community contributor (ducky, green ring). */
    contributor(o: Omit<AwPerson, "role">): string;
    /** A circular `<clipPath>` for avatars, to share one across person nodes. */
    avatarClip(id: string): string;
    /** An output box (`.fm-out`): an icon in a rounded square. */
    box(o: AwNode & { icon: string; fill?: string }): string;
    /** A label pill (`.fm-pill`, `cls` `b` blue, `g` grey); the text centres right of `x`, leaving room for a node disc. */
    pill(o: { x: number; y: number; w: number; label: string; cls?: string }): string;
    /** A rounded chip with an icon and label centred at `cx`. */
    chip(o: { cx: number; y: number; w: number; icon: string; label: string }): string;
    /** An arrowhead `<marker>` (default 7 units) for `marker-end="url(#<id>)"`; place inside `<defs>`. */
    arrow(id: string, fill: string, size?: number): string;
    /** Arrowhead markers `<prefix>P` (purple, agent work) and `<prefix>B` (blue, people and GitHub); place inside `<defs>`. */
    arrows(prefix: string): string;
    /** A flow edge (`.fm-wire`); with `prefix`, it ends in that prefix's arrowhead. */
    wire(o: { id?: string; d: string; color?: "p" | "b"; prefix?: string }): string;
    /** An `<svg>` element (default class `fm-svg`) with the markup as children; `label` makes it an accessible image. */
    svg(o: { cls?: string; viewBox?: string; label?: string }, markup?: string): SVGSVGElement;
    /** A swimlane header: the band, lane titles (ids `<id><i>`, `.mra-lane`) and dividers `height` tall. */
    lanes(rows: readonly AwLane[], o: { id: string; width: number; height: number }): string;
    /** Flow edges (`.fm-wire`), each followed by its `.mra-l` label, which lights while the edge is `.hot`. */
    edges(rows: readonly AwEdge[], o?: AwEdgeOptions): string;
    /** Ease in-out (quadratic) on 0..1. */
    ease(u: number): number;
    /** Start of each step and the end of the last, for steps of `ms` or `step`. */
    timeline(seq: readonly AwStep[], start: number, step: number): { at: number[]; end: number };
    /** A looping process: a token walks `seq`, lighting nodes and lanes, with hooks for slide-specific drawing. */
    process(o: AwProcessOptions): AwProcess;
    /** A scripted process: cues and dot flights a slide schedules per cycle and plays each frame. */
    cues(o: AwCuesOptions): AwCues;
    /** A concept slide (`.cn`), ready for `slides.push`; it resets and ticks its visual before the slide's own hooks. */
    concept(o: AwConceptOptions): Slide;
    /** A light, gridless concept band theme (soft grey, black glows); override `ang`, `accent`, `music` and the rest. */
    conceptTheme(o?: Partial<Theme>): Theme;
    /** A board of green swatches and code glyphs flipping over: code turning into features. */
    tiles(o?: AwTilesOptions): AwVisual;
    /** Two lanes racing: one slow lap against many fast ones, each landing a mark in its tray. */
    race(o: AwRaceOptions): AwVisual;
    /** The deck's people mode, from `<meta name="cracktro-people">`; anything but `github` is `mascots`. */
    people(): PeopleMode;
    /** Resolves a person: an engine, `@login` with its GitHub avatar (`github` mode only; throws on an invalid login), else a mascot (logins ignored). */
    who(p: AwWho, i?: number): AwWhoFace;
    /** A seeded random source (mulberry32) on [0, 1). */
    rand(seed: number): () => number;
    /** A horizontal, scrolling timeline of dated events with a big outlined month, stepped by the slide. */
    history(o: AwHistoryOptions): AwHistory;
    /** A GitHub Insights-style contribution grid (one square per day) that fills up to a date, e.g. following `history`'s `onProgress`. */
    activity(o: AwActivityOptions): AwActivity;
    /** People and agents as floating bubbles in labelled group boxes; they push apart and dodge the pointer. */
    crew(o: AwCrewOptions): AwVisual;
  }

  interface API {
    /** Create an SVG root. Use trusted markup or SVG DOM nodes for its children. */
    h(tag: "svg", attrs?: Record<string, any>, ...children: Child[]): SVGSVGElement;
    /** Append children in order, recursively flattening arrays and omitting null and undefined. */
    h<K extends keyof HTMLElementTagNameMap>(tag: K, attrs?: Record<string, any>, ...children: Child[]): HTMLElementTagNameMap[K];
    h(tag: string, attrs?: Record<string, any>, ...children: Child[]): HTMLElement | SVGSVGElement;
    letters(text: string, className?: string): HTMLElement;
    resetIndex(): number;
    /** A key cap: `<kbd class="cr-kbd">`. */
    kbd(key: Child): HTMLElement;
    /** Key caps side by side (`span.cr-keys`), one per key; arrays are flattened. */
    keys(...keys: (Child | readonly Child[])[]): HTMLElement;
    /** A slide heading, `header.cr-head`: an optional `.kicker`, an `h2` title and an optional `p.cr-lede`. */
    head(kicker: Child, title: Child, lede?: Child): HTMLElement;
    /** A card, `div.cr-card`: an optional `.cr-card-label`, an optional `h3` title, then the body. */
    card(label: Child, title: Child, ...body: Child[]): HTMLElement;
    /** Manage descendant data-step items (integer 0..n) with cr-reveal-item and exactly one cr-reveal-future/current/previous class, and toggle cr-reveal-lit on descendants whose data-lit lists the current step ("1 3"). Mirrors the step on `el.dataset.step` and calls `options.onStep(step, n)` after every change. n is the consumable press count; omitted/0 keeps every item current and visible. Items are captured at construction. Throws on invalid counts, markers or onStep. */
    reveal(el: HTMLElement, n?: number, options?: RevealOptions): Reveal;
    /** A Show evidence button for a slide: it opens `cfg` in a modal panel and holds the slide (clock, tick, CSS animations) until Esc or Close returns focus to it; a linked presenter or audience window opens and closes the same panel. Throws on an invalid config. */
    evidence(cfg: Evidence): HTMLButtonElement;
    /** Opens `cfg` in a modal phone dialog over the deck (replacing an open one) and returns its close function. While open the page is inert and deck keys, clicks and swipes are swallowed; Esc, Done or a backdrop click closes it and returns focus. */
    phone: ((cfg: Phone) => () => void) & { close(): void; isOpen(): boolean };
    /** Registers a slide module (deck/<id>.js) for the next `create` without `slides`; load order is deck order. Throws on a missing id or build, or a duplicate id. */
    slide(module: SlideModule): void;
    create(config?: Config): Controller;
    /** A WebAudio synth for `config.sound` from a declaration of band music and in-slide sounds (or a function of the voice kit returning one). */
    synth(def?: SynthDef | ((kit: SynthKit) => SynthDef)): Sound & Record<string, any>;
    /** The controller the last `create()` returned, or `null` before one ran; scripts and tests reach the running deck here. */
    deck(): Controller | null;
    /** The resolved family list for a type role, for canvas text (ctx.font cannot read CSS variables). */
    font(role?: "sans" | "display" | "mono"): string;
    /** True when the viewer turned animations off (Q, a link's `motion=0`) or the system asks for reduced motion; slide code checks it instead of `matchMedia`. */
    reducedMotion(): boolean;
    /** The current slide's clock in ms, `performance.now()` less the time it spent parked by a jump out of a tour (the clock `tick(t)` gets); slide code times its steps with it so a resumed tour continues from the exact step it left. */
    now(): number;
    /** True when the page loaded as an embedded slide (`?slide=<id>&embed=1`): one slide, no chrome, input or sound. */
    readonly embed: boolean;
    /** True in the presenter window (`#<id>&presenter=<sid>`, <sid> pairing it with the audience window that opened it): live slide beside notes, next slide, timer and controls, synced with the audience window. */
    readonly presenter: boolean;
    /** Helpers for drawing agentic workflows: engines, Octicons and flow nodes (agents, people, outputs, wires). */
    readonly aw: AW;
    /** The Cracktro release this runtime shipped in, stamped by the runtime bundle or by the scaffold from `gh skill install` metadata; `null` for an unversioned source checkout or copy. */
    readonly release: Release | null;
  }

  /** A canonical Cracktro release: `repo` is always `githubnext/cracktro`, `tag` an immutable `vMAJOR.MINOR.PATCH` tag. */
  interface Release {
    readonly repo: string;
    readonly tag: string;
  }
}

/** Brand Grid (engine/brand-grid.js, opt-in): a scale-adaptive, constraint-aware logo slide. Guide: brand-grid.md. */
declare namespace CracktroDeck {
  /** One namespaced logger: a no-op unless its namespace is enabled. A lone function argument is called lazily. */
  interface DebugLogger {
    (...args: any[]): void;
    enabled: boolean;
    readonly namespace: string;
    extend(sub: string, sep?: string): DebugLogger;
  }

  /** debug.js's factory (window.CracktroDebug; Node: skills/cracktro/debug.mjs). */
  interface DebugFactory {
    (namespace: string): DebugLogger;
    /** Replaces the enabled patterns: comma- or space-separated, `*` wildcards, `-` prefix excludes. */
    enable(patterns: string): void;
    /** Disables every namespace and returns the previous patterns. */
    disable(): string;
    enabled(namespace: string): boolean;
    /** Output sink: console.debug in browsers, console.error (stderr) in Node. */
    log(...args: any[]): void;
  }
}

declare namespace CracktroDeck.BrandGrid {
  type Status = "verified" | "unknown" | "restricted" | "unresearched";
  type Rule = "scale" | "move" | "opacity" | "clip" | "rotate" | "recolor" | "effects";
  type ModeId = "spotlight" | "grid" | "reveal" | "zoom" | "mosaic" | "wall" | "cohorts";
  type Entrance = "universe" | "rows" | "scatter";
  type Rotation = "rows" | "regions" | "cohorts" | "columns" | "scatter";
  type Exit = "cascade" | "reverse" | "collapse" | "sweep";

  interface Mode {
    id: ModeId;
    /** Largest brand count the mode is preferred for (a preference, never a capacity promise). */
    max: number;
    label: string;
    /** Logos in the recognition wave. */
    recognition: number;
    /** Wave size multiplier during expansion. */
    growth: number;
    /** Most logos the mode shows at once (the computed capacity still wins). */
    visible: number;
    rotation: Rotation;
  }

  /** A local brand: an approved SVG (`svg` markup) or PNG/SVG file (`src`); a local id takes precedence over the upstream slug. */
  interface LocalBrand {
    id: string;
    name?: string;
    /** Artwork width / height. */
    aspect: number;
    svg?: string;
    src?: string;
    fill?: string;
    aka?: string[];
    /** Inline brand-guidelines record (schema.json), instead of a registry entry. */
    meta?: unknown;
    /** Fictional demonstration brand. */
    synthetic?: boolean;
  }

  interface CatalogEntry {
    id: string;
    name: string;
    source: "simple-icons" | "local" | "synthetic";
    aspect: number;
    fill: string | null;
    render: { kind: "glyph" | "svg" | "img"; [k: string]: unknown };
    status: Status;
    /** Brand-guidelines record (registry or inline `meta`), or null when unresearched. */
    record: unknown | null;
    /** Upstream says the brand publishes guidelines. */
    guidelines?: boolean;
    aka: string[];
  }

  interface Catalog {
    /** `slug`, `si:<slug>` (force upstream) or `local:<id>` (force local). */
    get(id: string): CatalogEntry | null;
    search(query: string, limit?: number): CatalogEntry[];
    readonly size: number;
    readonly upstream: unknown;
    readonly registry: Record<string, unknown>;
  }

  /** A brand that passed resolve(): renderable, with its mechanically enforceable constraints. */
  interface Brand {
    id: string;
    name: string;
    status: Status;
    variant: string | null;
    aspect: number;
    fill: string | null;
    /** Minimum logo height in stage px (verified minimum, draft fallback, and the recognition floor). */
    minH: number;
    clear: { ratio: number; basis: "height" | "width" | "min-side" | "max-side"; minPx: number };
    /** Transformations the guidelines permit; anything else is instant or static. */
    allow: Record<Rule, boolean>;
    synthetic: boolean;
    /** Shown with draft fallbacks (draft compliance only). */
    draft: boolean;
    issues: string[];
  }

  interface Resolved {
    brands: Brand[];
    excluded: { id: string; name?: string; status?: Status; reasons: string[]; issues?: string[] }[];
    warnings: string[];
    /** Human review items: legal permission and trademark authorization are outside automated validation. */
    review: { id: string; detail: string }[];
  }

  interface Timing {
    fade: number;
    move: number;
    stagger: number;
    waveSpread: number;
    hold: number;
    holdMin: number;
    accelerate: number;
    saturate: number;
    swapOut: number;
    swapIn: number;
    /** Full-opacity seconds per logo when throughput starts. */
    exposure: number;
    /** Exposure floor as turnover accelerates. */
    exposureMin: number;
    rotateEvery: number | null;
    /** Allow rotation groups to start while earlier swaps are still fading (default false). */
    overlap: boolean;
    rotateAccelerate: number;
    /** Throughput seconds, or "auto": until every brand has been shown, capped by throughputMax. */
    throughput: number | "auto";
    throughputMax: number;
    final: number;
    exitFade: number;
    exitSpread: number;
    conclude: number;
    /** Scale sequence: grid logos condense into unit squares, outer ring first, over this span. */
    dissolve: number;
    /** Scale sequence: pull-back, the squares contract to unit size (powers of ten). */
    zoom: number;
    /** Scale sequence: unit squares fill the grid row by row outward from the centre row of logos, each row wiping left to right. */
    fill: number;
    /** Scale sequence: the logo band fills with the remaining unit squares, left to right. */
    grow: number;
    /** Departure: squares clear before the final logos leave. */
    unitsOut: number;
  }

  /** Unit squares: one per brand, neutral markers, never logo artwork. */
  interface Units {
    /** "brand": the brand's approved primary colour; "neutral": one grey. */
    color: "brand" | "neutral";
    neutral: string;
    pitchMax: number;
    pitchMin: number;
    /** Square side as a share of the pitch. */
    size: number;
  }

  /** Layout and choreography options (all optional; seconds for timing, stage px for sizes). */
  interface Options {
    stage?: { width: number; height: number };
    margin?: number;
    titleBand?: number;
    labelBand?: number;
    spacing?: number;
    density?: number;
    minLogoHeight?: number;
    maxLogoHeight?: number;
    maxLogoWidth?: number;
    optical?: number;
    compliance?: "strict" | "draft";
    fallback?: { minHeight: number; clear: number };
    mode?: ModeId | "auto";
    maxVisible?: number;
    /** Overlay area at the centre of the content rect (stage px), kept free of logos and unit squares. */
    reserve?: { w: number; h: number } | null;
    anchors?: string[];
    waves?: number[] | null;
    entrance?: Entrance;
    rotation?: Rotation | "auto";
    exit?: Exit;
    final?: "current" | "prominent";
    /** Scale sequence (powers of ten, unit fill): "auto" for large-scale cohorts, true or false to force. */
    scale?: boolean | "auto";
    units?: Partial<Units>;
    easing?: string | [number, number, number, number];
    drift?: number;
    seed?: number;
    samples?: number;
    timing?: Partial<Timing>;
  }

  interface Rect {
    x: number;
    y: number;
    w: number;
    h: number;
  }

  interface Capacity {
    cols: number;
    rows: number;
    /** Most logos that fit at once at their minimum size and clear space. */
    capacity: number;
    cell: { w: number; h: number };
    content: Rect;
  }

  /** Offset an entering logo starts from, or an exiting logo ends at (stage px); null when it fades in place. */
  type Drift = { x: number; y: number } | null;

  type StepItem =
    | { kind: "stay"; to: Rect }
    | { kind: "enter"; to: Rect; delay: number; dur: number; drift: Drift }
    | { kind: "exit"; from: Rect; delay: number; dur: number; drift: Drift }
    | { kind: "move"; from: Rect; to: Rect; delay: number; dur: number }
    /** Fade out at from for out seconds, then fade in at to over the last in seconds of dur. */
    | { kind: "swap"; from: Rect; to: Rect; delay: number; dur: number; out: number; in: number };

  interface Step {
    phase: Frame["phase"];
    /** Start and end in timeline seconds. Item delays are relative to t0 and can be negative. */
    t0: number;
    t1: number;
    items: Map<string, StepItem>;
  }

  interface Plan {
    mode: ModeId;
    /** Phase start times in seconds: A recognition, B expansion, C saturation, D throughput, E final reveal, F departure. */
    marks: { A: number; B: number; C?: number; D?: number; E: number; F: number; conclude: number; end: number };
    steps: Step[];
    frame: { W: number; H: number; content: Rect; obstacles: (Rect & { kind: "title" | "reserve" })[] };
    /** Most logos present at once (the slide's DOM slot count). */
    maxPresent: number;
    options: Required<Options> & { timing: Timing };
    byId: Map<string, Brand>;
    /** Scale sequence summary (absent when it is off or cannot fit). */
    scale?: {
      pitch: number;
      side: number;
      /** Logos in the final composition (the grid row nearest the centre, held still throughout). */
      final: number;
      /** Unit squares: final + squares = brand count. */
      squares: number;
      slots: number;
      marks: { condense: number; pullback: number; fill: number; band: number };
    };
    /** Unit square timeline (struct of typed arrays); read it with unitsAt. */
    units?: { n: number; ids: string[]; colors: string[]; col: Uint16Array; first: number; last: number };
    [k: string]: unknown;
  }

  interface Frame {
    t: number;
    phase: "A" | "B" | "C" | "D" | "E" | "F";
    logos: { id: string; x: number; y: number; w: number; h: number; opacity: number }[];
  }

  interface Finding {
    code: string;
    id: string;
    phase: string;
    /** Timeline second of the failing sampled frame. */
    t: number;
    detail: string;
  }

  interface Report {
    ok: boolean;
    /** Constraint violations in sampled frames (intermediate animation states included). */
    errors: Finding[];
    warnings: string[];
    /** Smallest stage-to-CSS-pixel scale at which every verified minimum still holds; minimums are in stage pixels. */
    minDisplayScale: number;
    excluded: Resolved["excluded"];
    review: Resolved["review"];
    notes: string[];
    stats: { frames: number; ms: number };
    /** Mechanical brand constraints only; legal permission and trademark authorization need human review. */
    scope: string;
  }

  interface SlideConfig extends Options {
    brands: (string | { id: string; variant?: string })[];
    catalog?: Catalog;
    upstream?: unknown;
    local?: LocalBrand[];
    registry?: Record<string, unknown>;
    title?: string;
    subtitle?: string;
    /** The simple-icons web font (`catalog.mjs install` copies it to DECK/brand-fonts/), lazy-loaded when a glyph is shown. */
    fontUrl?: string;
    /** Optional on-stage label for synthetic data (otherwise it is in the accessible name and notes). */
    syntheticLabel?: string;
    /** Called before drawing each distinct timeline time, in seconds. */
    onRender?(t: number, plan: Plan): void;
    notes?: string;
    group?: string;
  }

  interface BrandSlide extends Slide {
    plan: Plan;
    resolved: Resolved;
    /** Validation of sampled frames (computed on first read). */
    readonly report: Report;
    /** Jump to a timeline time in seconds (previews, recordings, tests). */
    seek(t: number): void;
  }

  interface API {
    readonly MODES: Mode[];
    readonly DEFAULTS: Required<Options> & { timing: Timing };
    readonly ENTRANCES: Entrance[];
    readonly ROTATIONS: Rotation[];
    readonly EXITS: Exit[];
    /** Band theme for a Brand Grid row: the concept slides' light gridless band, pure white. */
    theme(overrides?: Partial<Theme>): Theme;
    catalog(src?: { upstream?: unknown; local?: LocalBrand[]; registry?: Record<string, unknown> }): Catalog;
    resolve(list: SlideConfig["brands"], catalog: Catalog, options?: Options): Resolved;
    capacity(brands: Brand[], options?: Options): Capacity;
    recommend(count: number, capacity: number, options?: Options): { mode: ModeId; preferred: ModeId; label: string; reason: string };
    plan(brands: Brand[], options?: Options): Plan;
    sample(plan: Plan, t: number): Frame;
    /** Unit squares present at t (centres, sides, alphas; i indexes plan.units). Buffers are reused: copy before awaiting. */
    unitsAt(plan: Plan, t: number): { n: number; i: Int32Array; x: Float64Array; y: Float64Array; s: Float64Array; a: Float64Array };
    validate(plan: Plan, resolved?: Resolved, options?: { labelled?: boolean; /** Stage-to-CSS-pixel scale the slide is shown at; warns when logos fall below their minimums. */ displayScale?: number }): Report;
    /** Fictional, clearly labelled demonstration brands with verified synthetic metadata. */
    synthetic(count: number, options?: { seed?: number }): LocalBrand[];
    loadFont(url?: string, family?: string): Promise<boolean>;
    slide(config: SlideConfig): BrandSlide;
    /** WCAG contrast ratio of a colour on white. */
    contrast(hex: string): number;
    easing(name: Options["easing"]): (x: number) => number;
  }
}

declare const CracktroDeck: CracktroDeck.API;

interface Window {
  /** Brand Grid engine (engine/brand-grid.js), when a deck loads it. */
  CracktroBrandGrid?: CracktroDeck.BrandGrid.API;
  CracktroDeck: CracktroDeck.API;
  /**
   * Namespaced diagnostic logger (debug.js beside runtime.js). The runtime loads it only when debugging is requested
   * with `?debug=<patterns>`, `localStorage.debug` or `window.DEBUG`, for example `?debug=cracktro:*,-cracktro:nav`.
   */
  CracktroDebug?: CracktroDeck.DebugFactory;
  /** Debug namespace patterns read by debug.js when `?debug=` and `localStorage.debug` are absent. */
  DEBUG?: string;
  /** The slide renderer and PDF engine (pdf.js beside runtime.js), loaded on first export or WebMCP snapshot. */
  CracktroPdf?: {
    /** Draws an element as one frame at width x height: computed styles inlined into an SVG foreignObject, canvases, fonts and images as data URLs; `skip` drops elements. */
    picture(el: Element, opts: { width: number; height: number; skip?: (el: Element) => boolean }): Promise<HTMLImageElement>;
    /** JPEG bytes of a canvas; rejects with a SecurityError where the browser taints foreignObject pictures. */
    jpeg(canvas: HTMLCanvasElement, quality?: number): Promise<Uint8Array>;
    /** One PDF of JPEG pages, each edge to edge with an outline entry named by its title. */
    build(pages: { jpeg: Uint8Array; width: number; height: number; title?: string }[], meta?: { title?: string }): Blob;
  };
}
