"""Pytest + AST zero-float hygiene gate for Constant 23c verification suite."""
import ast
from pathlib import Path
import sys

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

import verify_zero_float as vzf


def test_ast_zero_float_hygiene() -> None:
    src = (REPO_ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found: {node.value!r}")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError("Reference to float() found")
        if isinstance(node, ast.Div):
            raise AssertionError("True division '/' operator found (must use Fraction or //)")


def test_telescoping_identities() -> None:
    vzf.check_telescoping_identities(30)


def test_peak_parity_families() -> None:
    vzf.check_peak_parity_families()


def test_gram_quartic_and_wick() -> None:
    vzf.check_gram_quartic_and_wick()


def test_analytic_rational_margins() -> None:
    vzf.check_analytic_rational_margins()


def test_sylvester_dichotomy_exhaustive() -> None:
    vzf.check_sylvester_dichotomy_exhaustive()


def test_exact_small_counts() -> None:
    vzf.check_exact_small_counts()


def test_negative_controls() -> None:
    vzf.check_negative_controls()
