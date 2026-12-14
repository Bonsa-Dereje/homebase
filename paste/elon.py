from manim import *
import random
import subprocess
from contextlib import ExitStack
from pathlib import Path

# 9:16 portrait canvas (1080x1920)
config.frame_height = 8
config.frame_width = 4.5

FONT_DIR = Path("fonts")
AUDIO = sorted(Path("audio").glob("*.mp3"))[0]

GOLD_ = "#ffd36e"
RED_ = "#ff3b2f"
GREEN_ = "#3ddc84"
BLUE_ = "#4aa8ff"


# ------------------------------------------------------------------ fonts
def find_font(folder, hint=None):
    files = sorted(f for f in (FONT_DIR / folder).rglob("*")
                   if f.suffix.lower() in (".ttf", ".otf"))
    if hint:
        m = [f for f in files if hint.lower() in f.name.lower()]
        if m:
            return m[0]
    return files[0]


def font_kwargs(path):
    """family / weight / slant read from the font file via fontconfig."""
    try:
        out = subprocess.run(
            ["fc-scan", "--format", "%{family[0]}|%{weight}|%{slant}", str(path)],
            capture_output=True, text=True).stdout.strip()
        fam, w, s = out.split("|")
        w, s = float(w), float(s)
    except Exception:
        return dict(font=path.stem, weight="NORMAL", slant="NORMAL")
    weight = ("THIN" if w <= 20 else "LIGHT" if w <= 60
              else "NORMAL" if w < 180 else "BOLD")
    return dict(font=fam, weight=weight, slant="ITALIC" if s > 0 else "NORMAL")


FILES = {
    "head": find_font("coolvetica", "Hv Comp"),
    "body": find_font("coolvetica", "Rg.otf"),
    "script": find_font("relationship_of_melodrame"),
}


# ------------------------------------------------------------------ props
def make_rocket(s=1.0):
    body = RoundedRectangle(corner_radius=0.2, width=0.55, height=1.5,
                            fill_color=WHITE, fill_opacity=1, stroke_width=0)
    nose = Triangle(fill_color="#e0e0e0", fill_opacity=1, stroke_width=0)
    nose.scale_to_fit_width(0.55).stretch_to_fit_height(0.6)
    nose.next_to(body, UP, buff=-0.05)
    fin_l = Polygon([0, 0, 0], [-0.35, -0.5, 0], [0, -0.5, 0],
                    fill_color="#444444", fill_opacity=1, stroke_width=0)
    fin_l.next_to(body, LEFT, buff=-0.02, aligned_edge=DOWN)
    fin_r = fin_l.copy().flip(UP).next_to(body, RIGHT, buff=-0.02, aligned_edge=DOWN)
    window = Circle(radius=0.12, fill_color=BLUE_, fill_opacity=1,
                    stroke_color="#888888", stroke_width=2)
    window.move_to(body.get_center() + UP * 0.25)
    flame = Triangle(fill_color="#ffb02e", fill_opacity=1, stroke_width=0)
    flame.rotate(PI).scale_to_fit_width(0.35).stretch_to_fit_height(0.8)
    flame.next_to(body, DOWN, buff=-0.05)
    core = Triangle(fill_color="#fff3b0", fill_opacity=1, stroke_width=0)
    core.rotate(PI).scale_to_fit_width(0.18).stretch_to_fit_height(0.45)
    core.next_to(body, DOWN, buff=-0.05)
    r = VGroup(flame, core, fin_l, fin_r, body, nose, window)
    r.flame, r.core = flame, core
    return r.scale(s)


def attach_flicker(r):
    t = [0.0]

    def u(m, dt):
        t[0] += dt
        r.flame.set_opacity(0.75 + 0.25 * np.sin(t[0] * 40))
        r.core.set_opacity(0.8 + 0.2 * np.sin(t[0] * 55))

    r.add_updater(u)
    return u


def cross(p, size=0.5):
    p = np.array(p, dtype=float)
    return VGroup(Line(p + UL * size, p + DR * size),
                  Line(p + UR * size, p + DL * size)
                  ).set_color(RED_).set_stroke(width=9)


def make_car():
    body = RoundedRectangle(corner_radius=0.15, width=1.8, height=0.45,
                            fill_color=RED_, fill_opacity=1, stroke_width=0)
    cabin = RoundedRectangle(corner_radius=0.18, width=1.0, height=0.4,
                             fill_color="#cc2a20", fill_opacity=1, stroke_width=0)
    cabin.next_to(body, UP, buff=-0.05)
    wheels = VGroup(*[
        Circle(radius=0.2, fill_color="#111111", fill_opacity=1,
               stroke_color=WHITE, stroke_width=2).move_to(body.get_bottom() + RIGHT * dx)
        for dx in (-0.55, 0.55)])
    return VGroup(cabin, body, wheels)


DIRS = [np.array([np.cos(a), np.sin(a), 0]) for a in np.linspace(0, TAU, 10, endpoint=False)]


class Elon(Scene):
    # ---------------------------------------------------------- helpers
    def T(self, key, s, w, color=WHITE, maxh=None):
        m = Text(s, color=color, **self.F[key]).scale_to_fit_width(w)
        if maxh and m.height > maxh:
            m.scale_to_fit_height(maxh)
        return m

    def P(self, *anims, rt=1.0, rf=smooth):
        self.play(*anims, run_time=rt, rate_func=rf)
        self.clk += rt

    def W(self, t):
        if t > self.clk:
            self.wait(t - self.clk)
            self.clk = t
        elif self.clk - t > 0.15:
            print(f"[sync] running {self.clk - t:.2f}s late for t={t}")

    def boom(self, pos, size=0.9):
        core = Circle(radius=0.08, stroke_width=0, fill_color="#fff3b0",
                      fill_opacity=1).move_to(pos)
        ring = Circle(radius=0.08, stroke_color="#ffb02e", stroke_width=4).move_to(pos)
        sparks = VGroup(*[Line(ORIGIN, 0.18 * d, color="#ff7a1a", stroke_width=3).move_to(pos)
                          for d in DIRS])
        self.add(core, ring, sparks)
        anims = [core.animate.scale(size / 0.08).set_opacity(0),
                 ring.animate.scale(size / 0.08 * 1.4).set_opacity(0)]
        anims += [s.animate.shift(d * size).set_opacity(0) for s, d in zip(sparks, DIRS)]
        return anims, VGroup(core, ring, sparks)

    def tag(self, s, color):
        t = self.T("body", s, 2.9, maxh=0.5)
        bar = Rectangle(width=0.08, height=t.height + 0.15, stroke_width=0,
                        fill_color=color, fill_opacity=1)
        return VGroup(bar, t).arrange(RIGHT, buff=0.18)

    def card(self, name, accent):
        t = self.T("head", name, 2.4, maxh=0.8)
        box = RoundedRectangle(corner_radius=0.15, width=t.width + 0.6,
                               height=t.height + 0.4, stroke_color=accent,
                               stroke_width=3, fill_color="#111111", fill_opacity=0.85)
        return VGroup(box, t)

    # ---------------------------------------------------------- scene
    def construct(self):
        random.seed(7)
        self.clk = 0.0
        self.camera.background_color = "#000000"
        with ExitStack() as stack:
            for p in set(FILES.values()):
                stack.enter_context(register_font(str(p)))
            self.F = {k: font_kwargs(p) for k, p in FILES.items()}
            print("[fonts]", self.F)

            self.add_sound(str(AUDIO))
            self.background()
            self.ch1()
            self.ch2()
            prev = self.ch3()
            prev = self.ch4(prev)
            self.ch5(prev)
            self.W(61.9)

    # ---------------------------------------------------------- background
    def background(self):
        strips = VGroup()
        n, fade_h = 24, 4.2
        h = fade_h / n
        for i in range(n):
            c = interpolate_color(ManimColor("#000000"), ManimColor("#9a9a9a"), (i / n) ** 1.5)
            r = Rectangle(width=4.5, height=h + 0.01, stroke_width=0,
                          fill_color=c, fill_opacity=1)
            r.move_to([0, -4 + fade_h - h / 2 - i * h, 0])
            strips.add(r)
        strips.set_z_index(-5)
        self.add(strips)

        stars = VGroup()
        for _ in range(90):
            d = Dot(point=[random.uniform(-2.25, 2.25), random.uniform(-4, 4), 0],
                    radius=random.uniform(0.008, 0.025), color=WHITE)
            d.set_opacity(random.uniform(0.4, 1))
            d.speed = random.uniform(0.05, 0.25)
            stars.add(d)

        def drift(m, dt):
            for d in m:
                d.shift(DOWN * dt * d.speed)
                if d.get_y() < -4.05:
                    d.set_y(4.05)

        stars.add_updater(drift)
        stars.set_z_index(-4)
        self.add(stars)

        planet = Circle(radius=1.8, stroke_width=0, fill_color="#d9532b", fill_opacity=1)
        planet.move_to(UP * 0.4)
        craters = VGroup()
        for _ in range(28):
            ang, rad = random.uniform(0, TAU), random.uniform(0, 1.6)
            c = Circle(radius=random.uniform(0.04, 0.18), stroke_width=0,
                       fill_color=random.choice(["#b8401f", "#e8683a", "#a33a1c"]),
                       fill_opacity=random.uniform(0.35, 0.7))
            c.move_to(planet.get_center() + rad * np.array([np.cos(ang), np.sin(ang), 0]))
            craters.add(c)
        ring = Circle(radius=2.05, stroke_color=WHITE, stroke_width=1.2,
                      stroke_opacity=0.6).move_to(planet.get_center())
        self.planet = VGroup(ring, planet, craters).set_z_index(-3)

    # ---------------------------------------------------------- 0.0 - 13.8
    def ch1(self):
        # "Three rockets exploded."
        rockets = VGroup()
        for x in (-1.2, 0, 1.2):
            rockets.add(make_rocket(0.45).move_to([x, 2.4, 0]))
        head = self.T("head", "THREE ROCKETS\nEXPLODED.", 3.6, maxh=2.2).move_to(UP * 0.2)
        self.P(FadeIn(rockets, shift=UP * 0.5), FadeIn(head, scale=0.7),
               rt=0.5, rf=rate_functions.ease_out_back)
        for i, r in enumerate(rockets):
            anims, fx = self.boom(r.get_center())
            extra = [head.animate.set_color(RED_)] if i == 0 else []
            self.P(r.animate.set_opacity(0), *anims, *extra, rt=0.35)
            self.remove(r, fx)

        # "He was almost out of money."
        self.W(1.8)
        label = self.T("body", "FUNDS", 1.2).move_to(DOWN * 0.75)
        h2 = self.T("head", "ALMOST OUT\nOF MONEY", 3.3, maxh=2.0).move_to(UP * 1.1)
        bar_bg = RoundedRectangle(corner_radius=0.17, width=3.2, height=0.34,
                                  stroke_color=WHITE, stroke_width=2).move_to(DOWN * 1.2)
        v = ValueTracker(1)
        fill = always_redraw(lambda: Rectangle(
            width=max(0.02, 3.1 * v.get_value()), height=0.24, stroke_width=0,
            fill_color=interpolate_color(ManimColor(RED_), ManimColor(GREEN_), v.get_value()),
            fill_opacity=1).move_to(bar_bg.get_left() + RIGHT * 0.05, aligned_edge=LEFT))
        self.add(fill)
        self.P(FadeOut(head), FadeIn(h2, shift=UP * 0.3), FadeIn(bar_bg), FadeIn(label),
               rt=0.5)
        self.P(v.animate.set_value(0), rt=1.6, rf=rate_functions.ease_in_cubic)
        self.W(4.0)
        self.remove(fill)

        # "Then, on the fourth try... everything changed."
        m1 = self.T("script", "then, on the fourth try...", 3.4, GOLD_).move_to(UP * 2.4)
        self.P(FadeOut(h2), FadeOut(bar_bg), FadeOut(label), FadeIn(m1, shift=UP * 0.2), rt=0.6)
        self.W(4.8)
        four = Text("4", color=WHITE, **self.F["head"]).scale_to_fit_height(3.0).move_to(UP * 0.3)
        self.P(FadeIn(four, scale=0.4), rt=0.6, rf=rate_functions.ease_out_back)
        self.W(6.2)
        flash = Rectangle(width=5, height=9, fill_color=WHITE, fill_opacity=1,
                          stroke_width=0).set_z_index(10)
        self.P(FadeIn(flash), rt=0.15)
        self.remove(four, m1)
        m2 = self.T("script", "everything\nchanged", 3.4, GOLD_).move_to(UP * 0.8)
        self.P(FadeOut(flash), FadeIn(m2, scale=1.2), rt=0.5)

        # "Elon Musk grew up in South Africa..."
        self.W(7.6)
        elon = self.T("head", "ELON", 3.3, maxh=2.0)
        musk = self.T("head", "MUSK", 3.4, maxh=2.0)
        title = VGroup(elon, musk).arrange(DOWN, buff=0.08).move_to(UP * 1.0)
        self.P(FadeOut(m2), FadeIn(self.planet, scale=0.9), FadeIn(title, shift=UP * 0.3), rt=1.0)
        self.W(9.4)
        self.P(title.animate.scale(0.45).move_to(UP * 2.9), rt=0.7,
               rf=rate_functions.ease_in_out_cubic)
        f1 = self.tag("SOUTH AFRICA", BLUE_).move_to(UP * 1.0)
        f2 = self.tag("BULLIED AS A KID", RED_).move_to(DOWN * 0.1)
        f3 = self.tag("CANADA AT 17", GOLD_).move_to(DOWN * 1.2)
        for t, f in ((10.2, f1), (11.4, f2), (12.6, f3)):
            self.W(t)
            self.P(FadeIn(f, shift=RIGHT * 0.4), rt=0.5)
        self.W(13.2)
        self.P(VGroup(title, f1, f2, f3).animate.shift(DOWN * 10), rt=0.6,
               rf=rate_functions.ease_in_cubic)
        self.remove(title, f1, f2, f3)

    # ---------------------------------------------------------- 13.8 - 26.2
    def ch2(self):
        self.W(13.8)
        tag1 = self.T("script", "a company he built", 3.2, GOLD_).move_to(UP * 2.9)
        zip_ = self.T("head", "ZIP2", 3.0, maxh=1.8).move_to(UP * 1.2)
        self.P(FadeIn(zip_, scale=0.5), FadeIn(tag1, shift=DOWN * 0.2),
               rt=0.6, rf=rate_functions.ease_out_back)
        self.W(15.5)
        sold = self.T("head", "SOLD", 2.4, RED_, maxh=1.2)
        sold_g = VGroup(sold, SurroundingRectangle(sold, color=RED_, buff=0.15,
                                                   stroke_width=6)).rotate(-12 * DEGREES)
        sold_g.move_to(DOWN * 0.3)
        self.P(FadeIn(sold_g, scale=2.5), rt=0.3, rf=rate_functions.ease_in_cubic)

        # "X dot com, which became PayPal"
        self.W(16.8)
        x = self.T("head", "X.COM", 3.3, maxh=1.6).move_to(UP * 0.8)
        self.P(FadeOut(zip_), FadeOut(tag1), FadeOut(sold_g), FadeIn(x, shift=UP * 0.3), rt=0.5)
        self.W(18.3)
        pp = self.T("head", "PAYPAL", 3.5, maxh=1.6).move_to(x)
        self.P(Transform(x, pp), rt=0.7)

        # "sold it to eBay for $1.5 billion"
        self.W(19.4)
        self.P(x.animate.scale(0.5).move_to(UP * 3.0), rt=0.5)
        lbl = self.T("script", "sold to eBay for", 3.0, GOLD_).move_to(UP * 1.7)
        bill = self.T("body", "BILLION DOLLARS", 2.6).move_to(DOWN * 1.1)
        cnt = ValueTracker(0)
        num = always_redraw(lambda: self.T(
            "head", f"${cnt.get_value():.1f}B", 3.2, GREEN_, maxh=2.0).move_to(UP * 0.2))
        self.P(FadeIn(lbl), FadeIn(bill), rt=0.4)
        self.add(num)
        self.P(cnt.animate.set_value(1.5), rt=2.0, rf=rate_functions.ease_out_cubic)

        # "Most people would have retired."
        self.W(23.2)
        self.remove(num)
        sub = self.T("script", "most people would have", 3.2, GOLD_).move_to(UP * 1.9)
        ret = self.T("head", "RETIRED", 3.3, maxh=1.8).move_to(UP * 0.4)
        self.P(FadeOut(x), FadeOut(lbl), FadeOut(bill), FadeIn(ret, scale=0.7), FadeIn(sub), rt=0.5)
        self.W(24.7)
        strike = Line(ret.get_left() + LEFT * 0.1, ret.get_right() + RIGHT * 0.1,
                      color=RED_, stroke_width=10)
        self.P(Create(strike), rt=0.4)
        self.W(26.2)
        self.ch2_leftover = VGroup(ret, sub, strike)

    # ---------------------------------------------------------- 26.2 - 41.4
    def ch3(self):
        inst = self.T("script", "instead...", 2.6, GOLD_).move_to(UP * 2.3)
        allin = self.T("head", "ALL IN", 3.2, maxh=2.0).move_to(UP * 0.4)
        self.P(FadeOut(self.ch2_leftover), FadeIn(inst), FadeIn(allin, scale=0.6),
               rt=0.5, rf=rate_functions.ease_out_back)

        # "SpaceX, and Tesla."
        self.W(28.4)
        cs = self.card("SPACEX", BLUE_).move_to(UP * 1.4)
        ct = self.card("TESLA", RED_).move_to(DOWN * 0.2)
        self.P(FadeOut(inst), FadeOut(allin), FadeIn(cs, shift=RIGHT), FadeIn(ct, shift=LEFT), rt=0.6)
        self.W(30.0)
        self.P(cs.animate.scale(0.5).move_to([-1.1, 3.4, 0]),
               ct.animate.scale(0.5).move_to([1.1, 3.4, 0]), rt=0.6,
               rf=rate_functions.ease_in_out_cubic)

        # "SpaceX's first three launches failed."
        row = VGroup(*[make_rocket(0.5).move_to([x, 1.1, 0]) for x in (-1.2, 0, 1.2)])
        self.P(FadeIn(row, shift=UP * 0.4), rt=0.5)
        crosses = VGroup()
        for t, r in zip((31.3, 32.0, 32.7), row):
            self.W(t)
            c = cross(r.get_center())
            crosses.add(c)
            self.P(Create(c), r.animate.rotate(-0.4), rt=0.3)
        failed = self.T("script", "three launches failed", 3.2, RED_).move_to(DOWN * 1.2)
        self.P(FadeIn(failed, shift=UP * 0.2), rt=0.4)

        # "Tesla was close to bankruptcy."
        self.W(33.6)
        bank = self.T("head", "NEAR\nBANKRUPTCY", 3.3, RED_, maxh=2.4).move_to(UP * 0.8)
        self.P(FadeOut(row), FadeOut(crosses), FadeOut(failed), FadeIn(bank, scale=1.3),
               Indicate(ct, color=RED_, scale_factor=1.2), rt=0.8)

        # "By 2008, he was nearly broke."
        self.W(35.4)
        y08 = self.T("head", "2008", 3.0, maxh=2.0).move_to(UP * 0.8)
        broke = self.T("script", "nearly broke", 3.0, RED_).move_to(DOWN * 0.9)
        self.P(FadeOut(bank), FadeIn(y08, scale=0.6), FadeIn(broke, shift=UP * 0.2),
               rt=0.5, rf=rate_functions.ease_out_back)

        # "Then the fourth launch worked."
        self.W(38.2)
        big = Text("4", color=WHITE, **self.F["head"]).scale_to_fit_height(3.4).move_to(UP * 0.8)
        big.set_opacity(0.35)
        worked = self.T("script", "it worked.", 3.0, GREEN_).move_to(DOWN * 1.6)
        self.P(FadeOut(y08), FadeOut(broke), FadeIn(big, scale=0.6), FadeIn(worked), rt=0.5)
        r = make_rocket(0.9).move_to(DOWN * 5.5)
        u = attach_flicker(r)
        self.add(r)
        self.P(r.animate.move_to(UP * 5.0), rt=1.9, rf=rate_functions.ease_in_cubic)
        r.remove_updater(u)
        self.remove(r)
        self.W(41.4)
        return VGroup(big, worked, cs, ct)

    # ---------------------------------------------------------- 41.4 - 55.6
    def ch4(self, prev):
        # "NASA gave SpaceX a huge contract..."
        nasa = self.T("head", "NASA", 3.0, maxh=1.6).move_to(UP * 2.6)
        sheet = Rectangle(width=1.7, height=2.1, fill_color=WHITE, fill_opacity=1, stroke_width=0)
        lines = VGroup(*[Line(LEFT * 0.6, RIGHT * 0.6, color="#999999", stroke_width=4)
                         .move_to(sheet.get_center() + UP * (0.6 - i * 0.3)) for i in range(4)])
        check = VMobject().set_points_as_corners(
            [[-0.35, -0.55, 0], [-0.1, -0.85, 0], [0.45, -0.2, 0]])
        check.set_stroke(GREEN_, 12).move_to(sheet.get_center() + DOWN * 0.45)
        doc = VGroup(sheet, lines).move_to(UP * 0.4)
        check.move_to(doc.get_center() + DOWN * 0.4)
        huge = self.T("script", "a huge contract", 3.0, GOLD_).move_to(DOWN * 1.5)
        self.P(FadeOut(prev), FadeIn(nasa, shift=DOWN * 0.3), FadeIn(doc, scale=0.5),
               FadeIn(huge), rt=0.6, rf=rate_functions.ease_out_back)
        self.W(42.5)
        self.P(Create(check), rt=0.5)

        # "...and Tesla survived."
        self.W(43.6)
        surv = self.T("head", "TESLA\nSURVIVED", 3.3, GREEN_, maxh=2.4).move_to(UP * 1.4)
        bolt = Polygon([0.15, 0.9, 0], [-0.35, -0.05, 0], [-0.02, -0.05, 0],
                       [-0.15, -0.9, 0], [0.35, 0.1, 0], [0.02, 0.1, 0],
                       fill_color="#ffd400", fill_opacity=1, stroke_width=0).move_to(DOWN * 1.4)
        self.P(FadeOut(nasa), FadeOut(doc), FadeOut(check), FadeOut(huge),
               FadeIn(surv, scale=0.7), FadeIn(bolt, scale=0.4), rt=0.6,
               rf=rate_functions.ease_out_back)
        self.P(Indicate(bolt, scale_factor=1.3), rt=0.8)

        # "Today, SpaceX lands rockets back on Earth"
        self.W(46.4)
        pad = Rectangle(width=2.4, height=0.15, fill_color="#888888", fill_opacity=1,
                        stroke_width=0).move_to(DOWN * 3.2)
        txt = self.T("head", "SPACEX LANDS\nROCKETS", 3.3, maxh=1.8).move_to(UP * 3.0)
        r = make_rocket(0.9).move_to(UP * 5.5)
        u = attach_flicker(r)
        self.add(r)
        self.P(FadeOut(surv), FadeOut(bolt), FadeIn(pad), FadeIn(txt), rt=0.5)
        target_y = pad.get_top()[1] + r.height / 2
        self.P(r.animate.move_to([0, target_y, 0]), rt=2.4, rf=rate_functions.ease_out_cubic)
        r.remove_updater(u)
        self.P(r.flame.animate.set_opacity(0), r.core.animate.set_opacity(0), rt=0.3)

        # "...and Tesla changed the car industry."
        self.W(50.0)
        txt2 = self.T("head", "TESLA CHANGED\nTHE CAR INDUSTRY", 3.5, maxh=1.8).move_to(UP * 3.0)
        car = make_car().move_to([-3.4, -1.2, 0])
        self.P(FadeOut(r), FadeOut(pad), FadeOut(txt), FadeIn(txt2), rt=0.4)
        self.P(car.animate.move_to([3.4, -1.2, 0]), rt=0.8, rf=rate_functions.ease_in_out_sine)

        # "The lesson? If you're not willing to risk it all..."
        self.W(51.2)
        lesson = self.T("script", "the lesson?", 3.0, GOLD_).move_to(UP * 2.9)
        self.P(FadeOut(txt2), FadeOut(car), FadeIn(lesson, shift=UP * 0.2), rt=0.5)
        self.W(52.4)
        risk = self.T("head", "RISK\nIT ALL", 3.3, maxh=3.0).move_to(UP * 0.5)
        self.P(FadeIn(risk, scale=1.4), rt=0.5, rf=rate_functions.ease_out_cubic)
        self.P(Indicate(risk, scale_factor=1.08, color=WHITE), rt=0.6)
        self.W(54.2)
        sub = self.T("script", "or you'll never build\nsomething huge", 3.4, GOLD_).move_to(DOWN * 2.0)
        self.P(FadeIn(sub, shift=UP * 0.2), rt=0.5)
        self.W(55.6)
        return VGroup(lesson, risk, sub)

    # ---------------------------------------------------------- 55.6 - 61.1
    def ch5(self, prev):
        self.P(FadeOut(prev), rt=0.4)
        q1 = self.T("script", "want more stories of", 3.2, GOLD_).move_to(UP * 2.7)
        q2 = self.T("head", "CEOS &\nLEGENDS", 3.3, maxh=2.6).move_to(UP * 1.0)
        q3 = self.T("script", "who built empires\nfrom nothing?", 3.3, GOLD_).move_to(DOWN * 1.0)
        self.P(LaggedStart(FadeIn(q1), FadeIn(q2, scale=0.7), FadeIn(q3, shift=UP * 0.2),
                           lag_ratio=0.4), rt=1.2)
        self.W(58.4)
        btn = VGroup(
            RoundedRectangle(corner_radius=0.3, width=2.6, height=0.8,
                             fill_color="#ff2e2e", fill_opacity=1, stroke_width=0),
            self.T("head", "FOLLOW", 1.7, maxh=0.5)).move_to(DOWN * 2.7)
        self.P(FadeIn(btn, scale=0.5), rt=0.5, rf=rate_functions.ease_out_back)
        self.P(Indicate(btn, scale_factor=1.12, color="#ff6b6b"), rt=0.7)
        self.P(Indicate(btn, scale_factor=1.12, color="#ff6b6b"), rt=0.7)
        self.W(60.0)
        r = make_rocket(0.8).move_to([-1.4, -6.0, 0])
        u = attach_flicker(r)
        self.add(r)
        self.P(r.animate.move_to([1.0, 6.0, 0]), rt=1.5, rf=rate_functions.ease_in_cubic)
        r.remove_updater(u)