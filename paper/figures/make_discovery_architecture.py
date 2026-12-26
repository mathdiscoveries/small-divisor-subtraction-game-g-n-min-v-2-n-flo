"""Discovery and proof architecture of the small-divisor game result.

Standalone: draws the path from exhaustive computation to the conjectured
formula, the human proof and its lemma graph, the Lean 4 formalization and
the reader-facing checks, as a left-to-right flow of labelled boxes.
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent
BLUE, ORANGE, AQUA, INK = '#257de0', '#f47230', '#00b894', '#222222'
FILL = {'compute': '#e3effc', 'proof': '#fde7dc', 'lean': '#d9f3ec'}
EDGE = {'compute': BLUE, 'proof': ORANGE, 'lean': AQUA}

BOXES = {
    # key: (x, y, w, h, kind, title, body)
    'search': (0.005, 0.56, 0.200, 0.36, 'compute', 'Exhaustive values',
               'mex recursion for\n$g_r(n)$, $1\\leq r\\leq 5$'),
    'pattern': (0.005, 0.08, 0.200, 0.36, 'compute', 'Pattern ($r\\geq 2$)',
                '$g_r(n)$ tracks $v_2(n)$,\ncapped by a logarithm'),
    'lemmas': (0.238, 0.56, 0.252, 0.36, 'proof', 'Arithmetic lemmas ($r\\geq 2$)',
               'moves from $n>2^r$ leave\n$\\geq 2^r$ tokens; $v_2(n-d)$\n'
               'rules; size bounds'),
    'induction': (0.238, 0.08, 0.252, 0.36, 'proof', 'Strong induction ($r\\geq 2$)',
                  'base $g_r(2^r)=2$; options\nattain $t<g$ and omit $g$'),
    'theorems': (0.525, 0.3, 0.190, 0.4, 'proof', 'Main results ($r\\geq 2$)',
                 '2 general theorems +\n2 corollaries\n(value & P-positions)'),
    'lean': (0.748, 0.56, 0.247, 0.36, 'lean', 'Lean 4 + Mathlib',
             'kernel-checked statements;\nstandard axioms only'),
    'checks': (0.748, 0.08, 0.247, 0.36, 'lean', 'Reader checks',
               'statement audit, sanity tests,\n'
               'witness box, recomputation'),
}
ARROWS = [('search', 'pattern'), ('pattern', 'induction'),
          ('lemmas', 'induction'), ('lemmas', 'theorems'),
          ('induction', 'theorems'), ('theorems', 'lean'),
          ('theorems', 'checks'), ('lean', 'checks')]


def anchor(key, side):
    x, y, w, h = BOXES[key][:4]
    return {'l': (x, y + h / 2), 'r': (x + w, y + h / 2),
            't': (x + w / 2, y + h), 'b': (x + w / 2, y)}[side]


def sides(a, b):
    ax, ay, aw, ah = BOXES[a][:4]
    bx, by, bw, bh = BOXES[b][:4]
    if abs(ax - bx) < 1e-9:
        return ('b', 't') if ay > by else ('t', 'b')
    return ('r', 'l') if ax < bx else ('l', 'r')


def main():
    plt.rcParams.update({'font.size': 8, 'font.family': 'DejaVu Sans'})
    fig, ax = plt.subplots(figsize=(6.8, 2.15), dpi=300)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    for key, (x, y, w, h, kind, title, body) in BOXES.items():
        ax.add_patch(FancyBboxPatch((x, y), w, h,
                                    boxstyle='round,pad=0,rounding_size=0.02',
                                    fc=FILL[kind], ec=EDGE[kind], lw=1.0))
        ax.text(x + w / 2, y + h - 0.06, title, ha='center', va='top',
                fontsize=7.4, fontweight='bold', color=INK)
        ax.text(x + w / 2, y + h * 0.36, body, ha='center', va='center',
                fontsize=7.3, color=INK, linespacing=1.25)
    for a, b in ARROWS:
        sa, sb = sides(a, b)
        ax.add_patch(FancyArrowPatch(anchor(a, sa), anchor(b, sb),
                                     arrowstyle='-|>', mutation_scale=8,
                                     color='#555555', lw=0.9,
                                     shrinkA=1, shrinkB=1))
    fig.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    fig.savefig(HERE / 'discovery_architecture.png', dpi=300)


if __name__ == '__main__':
    main()
