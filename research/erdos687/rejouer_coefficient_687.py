"""Generalize the checked source-margin replay to any coefficient below its limit."""
from pathlib import Path
import argparse
import re


def without(text, start, end):
    left = text.index(start)
    right = text.index(end, left)
    return text[:left] + text[right:]


def general_source(source):
    text = source[:source.index("theorem sharp_bound :")] + "end SourcePubliee687\n"
    text = without(text, "theorem sharp_stopped_correction", "end NumberTheoryLean.SourceRootErrorLower")
    text = without(text, "theorem sharp_root_survivor_lower", "end Erdos970Final")
    text = without(text, "namespace InterfaceSource687", "namespace SourcePubliee687")
    text = text.replace("import BorneNative687", "import StockFinNatif687", 1)
    text = text.replace("namespace ErdosSourceReferenceMargin", """noncomputable def rootCoefficient687 : ℝ :=
  -(1:ℝ)/100+2*ErdosBoundaryIntegral.signedCoefficientI/Erdos970Dependency.InvariantCostBound.costMass

namespace ErdosSourceReferenceMargin""", 1)
    text = text.replace("Real.exp Real.eulerMascheroniConstant/40", "(Real.exp Real.eulerMascheroniConstant*u)")
    text = text.replace("have hc : 0 < c_L := div_pos (Real.exp_pos _) (by norm_num)",
                        "have hc : 0 < c_L := mul_pos (Real.exp_pos _) hu", 1)
    first = text.index("    have pos :=", text.index("  have margin :"))
    stop = text.index("  have hevent :=", first)
    text = text[:first] + "    exact mul_lt_mul_of_pos_left below (Real.exp_pos _)\n" + text[stop:]
    names = {
        "sharp_reference_bound": "variable_reference_bound",
        "sharp_polynomial_margin": "variable_polynomial_margin",
        "retained_stopped_correction": "variable_stopped_correction",
        "retained_root_survivor_lower": "variable_root_survivor_lower",
        "retained_cutoff": "variable_cutoff",
    }
    for old, new in names.items():
        text = re.sub(r"\b" + old + r"\b", new + " u hu below", text)
        text = text.replace("theorem " + new + " u hu below",
                            "theorem " + new + " (u : ℝ) (hu : 0<u) (below : u<OAI.Erdos970.rootCoefficient687)")
    return text + "\n#print axioms SourcePubliee687.variable_cutoff\n"


def general_transfer(source):
    text = source[:source.index("theorem gain_one_two_hundred")]
    text = text.replace("namespace TransfertFin687", "namespace TransfertLimite687", 1)
    text = text.replace(" (tiny : d ≤ 1/100)", "").replace("sharp_band hd hhalf tiny", "sharp_band hd hhalf")
    text = text.replace("filter_upwards [hinf.eventually_ge_atTop 4,",
                        "have logsmall := Real.isLittleO_log_id_atTop.bound (show 0 < (1/50:ℝ) by norm_num)\n"
                        "  filter_upwards [hinf.eventually logsmall,hinf.eventually_ge_atTop 4,", 1)
    text = text.replace("with x hL hLL hx", "with x hsmall hL hLL hx", 1)
    text = text.replace("    linarith [mul_le_mul_of_nonneg_right tiny nneg,Real.log_le_sub_one_of_pos Lp]",
                        "    change ‖Real.log (Real.log (x:ℝ))‖ ≤ (1/50:ℝ)*‖Real.log (x:ℝ)‖ at hsmall\n"
                        "    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg nneg,abs_of_nonneg Lp.le] at hsmall\n"
                        "    linarith only [mul_le_mul_of_nonneg_right hhalf nneg,hsmall]")
    return text + "end TransfertLimite687\n#print axioms TransfertLimite687.transfer\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_name("StockFinNatif687.lean").read_text(encoding="utf-8")
    (args.directory / "MargeVariableNatif687.lean").write_text(
        general_source(source), encoding="utf-8", newline="\n")
    source = Path(__file__).with_name("TransfertFinNatif687.lean").read_text(encoding="utf-8")
    (args.directory / "TransfertLimiteNatif687.lean").write_text(
        general_transfer(source), encoding="utf-8", newline="\n")
