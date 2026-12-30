#!/usr/bin/env python3
"""Exact checks for the two charts and the Picard lattice in counterexample.tex."""

import sympy as sp

p = 11
a, b, u, x, y, q, w, s = sp.symbols("a b u x y q w s")
xi, zeta, e = sp.symbols("xi zeta e")


def P(x, y, q):
    return -x**4*y + 6*q*x*y


def H(x, y, q):
    r = q/x**3
    return -y/x**2 * (10 + 10*r + 5*r**2 + r**3)


def D(f):
    return 2*y*sp.diff(f, x) + 3*x**2*sp.diff(f, y)


def check(expr, *variables):
    """Test a rational identity in the indicated variables over F_11."""
    num, den = sp.cancel(expr).as_numer_denom()
    if sp.Poly(den, *variables, modulus=p).is_zero:
        raise ZeroDivisionError(den)
    remainder = sp.Poly(num, *variables, modulus=p)
    if not remainder.is_zero:
        raise AssertionError(remainder.as_expr())


def check_cubic():
    # Eliminate q only after differentiating with q held fixed.
    check((D(P(x, y, q)) - q**2).subs(q, y**2-x**3), x, y)
    check((D(H(x, y, q)) + 1).subs(q, y**2-x**3), x, y)
    check((D(x/y) + 1 - 3*w/y**2).subs(w, y**2-x**3), x, y)
    check(D(1/y) + 3*(x/y)**2, x, y)
    cubic = zeta - xi**3 - w*zeta**3
    check((-1+3*w*zeta**2)*sp.diff(cubic, xi)
          - 3*xi**2*sp.diff(cubic, zeta), xi, zeta, w)

    # Translation to T. Near the section zeta = xi^3 e with e a unit.
    check((-P(a, b, u) - (b/a)**p - u**2*H(a, b, u)).subs(u, b**2-a**3), a, b)
    check(H(s**2, s**3, 0) - 1/s, s)
    at_section = sp.cancel(H(xi/zeta, 1/zeta, u).subs(zeta, xi**3*e))
    if sp.Poly(at_section, xi, e, u, modulus=p).as_expr().subs(xi, 0) != 0:
        raise AssertionError("H must vanish on the section")


def check_overlap():
    check((w**6*b)**2 - (w**4*a)**3 - w**11 - w**12*(b**2-a**3-1/w), a, b, w)
    check(y**22 - x**33 - w**11 - (y**2-x**3-w)**p, x, y, w)
    a0, b0 = x**p/w**4, y**p/w**6
    check(P(a0, b0, 1/w) - P(x, y, w)**p/w**22, x, y, w)
    check(H(a0, b0, 1/w)/w**2 - H(x, y, w)**p, x, y, w)
    # T = gamma + H on the second chart.
    check((P(x, y, w) + (y/x)**p + w**2*H(x, y, w)).subs(w, y**2-x**3), x, y)
    check((w**3*y)**2 - (w**2*x)**3 - w - w**6*(y**2-x**3-w**-5), x, y, w)


def check_normalization():
    v, h = sp.symbols("v h")
    rho = v**6/u
    for relation in (rho**p-u*h**6, rho**2-v*h):
        check(relation.subs(h, v**p/u**2), v, u)

    # Each 2i is the least order in its residue class modulo 11.
    orders = [2*i for i in range(p)]
    if sorted(n % p for n in orders) != list(range(p)):
        raise AssertionError("Orders must cover all residue classes")
    exponents = [n//p for n in orders]
    gaps = sorted(m for n in orders for m in range(n % p, n, p))
    if exponents != [0]*6 + [1]*5 or gaps != [1, 3, 5, 7, 9]:
        raise AssertionError((exponents, gaps))
    lam = sp.Symbol("lam")
    loss = -sp.log(sum(sp.exp(-p*lam*i) for i in exponents)/p)
    if loss.diff(lam).subs(lam, 0) != len(gaps):
        raise AssertionError(loss)


def check_lattice():
    gram = sp.Matrix([[0, p], [p, -2*p]])
    change = sp.Matrix([[1, 1], [0, 1]])
    if change.det() != 1 or change.T*gram*change != sp.Matrix([[0, p], [p, 0]]):
        raise AssertionError("The basis F, F+G must give U(11)")


if __name__ == "__main__":
    check_cubic()
    check_overlap()
    check_normalization()
    check_lattice()
    print("Verified the cubic, chart changes, Smith exponents, gaps, loss slope and lattice.")
