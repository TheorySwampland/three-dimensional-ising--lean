module

public import Mathlib.Analysis.Polynomial.SignRight
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-! One-sided signs and their difference at each real point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Polynomial

def signLeft (x : ℝ) (p : ℝ[X]) : SignType :=
  signRight (-x) (p.comp (-X))

def jump (p : ℝ[X]) (x : ℝ) : ℝ :=
  (signRight x p : ℝ) - (signLeft x p : ℝ)

end UniqueCFT.Rigidity.Curve
end
