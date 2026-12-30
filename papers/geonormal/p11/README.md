# Verification of the characteristic-11 example

Run `python3 p11_checks.py` from this directory with Python 3 and SymPy.
The checks use exact arithmetic and were tested with SymPy 1.14.0.

The script accompanies the construction and Picard lattice calculation
in Section 9 of the manuscript (`counterexample.tex`).

- `check_cubic` verifies the derivation formulas, the translation to
  `T = z - b/a`, the residue of H at u = 0 and its vanishing on the section.
- `check_overlap` verifies the Frobenius and coordinate changes between
  the two charts, the formula for T on the second chart and the Jacobian
  equation.
- `check_normalization` checks the uniformizer identities, the Smith
  exponents, the gaps in the orders and the initial slope of the loss.
- `check_lattice` verifies the change of basis from F, G to F, F + G.

The manuscript proves the geometric assertions, including descent,
regularity and generation of the Picard group. The companion archive
`verification-scripts.zip` includes the Python checks. The older Singular
script `ekedahl.sing` concerns the previous construction and is omitted
from the archive.

## License

The scripts and documentation in this directory are licensed under the Apache
License 2.0. See [LICENSE](LICENSE).
