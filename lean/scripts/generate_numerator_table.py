"""Generate a table that Lean independently checks against the exact formulas."""
from itertools import product
from pathlib import Path

zero = (0,) * 5
sigma = (-7, 8, 0, 0, 8)
mu = ((-12, -5, 12, 14, 0), (8, 7, -8, -2, 0))
v = ((-24, -21, -9, -27, 0), (16, 25, 17, 7, 0))


def const(n):
    return ((n, 0, 0, 0, 0), zero)


def add_poly(a, b):
    return tuple(x + y for x, y in zip(a, b))


def mul_poly(a, b):
    return tuple(sum(a[i] * b[(k - i) % 5] for i in range(5)) for k in range(5))


def add(a, b):
    return tuple(add_poly(x, y) for x, y in zip(a, b))


def mul(a, b):
    x, y = a
    z, w = b
    return (add_poly(mul_poly(x, z), mul_poly(mul_poly(y, w), sigma)),
            add_poly(mul_poly(x, w), mul_poly(y, z)))


def wp(n):
    return (tuple(int(i == n % 5) for i in range(5)), zero)


def numerator(i, a, b):
    r, t = divmod(i, 5)
    if r == 0:
        seed = add(v, const((220 if a == b else 0) - 44))
    else:
        w44 = mul(const(44), wp(1))
        spectral = (const(44), w44, mu, mu, w44) if r == 1 else (const(44), mu, w44, w44, mu)
        fourier = const(0)
        for j, s in enumerate(spectral):
            fourier = add(fourier, mul(s, wp(j * (b - a))))
        seed = mul(wp((r + 1) * (a * a + b * b)), fourier)
    return mul(wp(t * (a + b)), seed)


def lean_pair(coeffs):
    return '⟨' + ', '.join('⟨' + ', '.join(map(str, xs)) + '⟩' for xs in coeffs) + '⟩'


def table_text():
    # Each array is exactly 25 entries, indexed by the row-major pair (a,b).
    header = """import MathProblems.SymmetricUnitaryFive.Construction

/-! This integer table is a performance cache, not an oracle.
The equality below is checked by ordinary Lean kernel evaluation. -/

namespace SymmetricUnitaryFive.Exact

def cachedNumerator (i : Fin 15) (a b : Fin 5) : Elt :=
  let j := a.val * 5 + b.val
  match i.val with
"""
    for i in range(15):
        items = [lean_pair(numerator(i, a, b)) for a, b in product(range(5), repeat=2)]
        branch = f'  | {i if i < 14 else "_"} => (#['
        header += branch + '\n      ' + ',\n      '.join(items) + f'\n    ] : Array Elt)[j]{{bang}}\n'
    # Array bang indexing would require Inhabited Elt; use getD with an explicit fallback.
    header = header.replace('[j]{bang}', '.getD j (ofInt 0)')
    return header + """
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem cachedNumerator_eq (i : Fin 15) :
    ∀ a b : Fin 5, cachedNumerator i a b = numerator i a b := by
  fin_cases i <;> decide +kernel

end SymmetricUnitaryFive.Exact
"""


if __name__ == "__main__":
    path = Path(__file__).resolve().parents[1] / 'MathProblems/SymmetricUnitaryFive/NumeratorTable.lean'
    path.write_text(table_text(), encoding='utf-8')
