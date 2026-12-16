module

public import UniqueCFT.Conformal.Diamond.FutureRegion
public import UniqueCFT.Conformal.Domain.TraceActual
public import UniqueCFT.Conformal.Spectrum.Locality
public import UniqueCFT.Conformal.Modular.Inclusion.Canonical
import Mathlib.Tactic.Linarith

/-! Each finite diamond is spacelike separated from an open translated
wedge. The actual Ising field is strongly local on these two regions,
so the vacuum is cyclic and separating before taking the cone limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum UniqueCFT.Modular UniqueCFT.Modular.Inclusion

def beside (T a : ℝ) : Set (Point 2) :=
  {x | -T < x 1 - x 0 ∧ T+a < x 1 + x 0}

theorem isOpen_beside (T a : ℝ) : IsOpen (beside T a) :=
  (isOpen_lt continuous_const ((continuous_apply 1).sub (continuous_apply 0))).inter
    (isOpen_lt continuous_const ((continuous_apply 1).add (continuous_apply 0)))

theorem beside_nonempty (T a : ℝ) : (beside T a).Nonempty := by
  refine ⟨![0,max (-T) (T+a) + 1,0],?_⟩
  change -T < max (-T) (T+a) + 1 - 0 ∧ T+a < max (-T) (T+a) + 1 + 0
  rw [sub_zero,add_zero]
  exact ⟨(le_max_left _ _).trans_lt (lt_add_one _),(le_max_right _ _).trans_lt (lt_add_one _)⟩

theorem first_lt {x : Point 2} (h : x ∈ openFutureCone 2) : |x 1| < x 0 := by
  have hp := h.1
  have hs := h.2
  simp [square_eq,Fin.sum_univ_two] at hs
  apply (sq_lt_sq₀ (abs_nonneg _) hp.le).mp
  rw [sq_abs]
  nlinarith only [hs,sq_nonneg (x 2)]

theorem separated {x y : Point 2} {T a : ℝ}
    (hx : x ∈ region T a) (hy : y ∈ beside T a) : Spacelike (x-y) := by
  apply Edge.spacelike_of_right
  have hu := first_lt hx.1
  have hl := first_lt hx.2
  simp [time] at hu hl
  change |y 0 - x 0| < y 1 - x 1
  rw [abs_lt]
  constructor <;> linarith only [hy.1,hy.2,(abs_lt.mp hu).2,(abs_lt.mp hl).2]

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R)

include hμ hR in
theorem standardAt (T : ℝ) {a : ℝ} (ha : 0 < a) :
    StandardAt (algebra R T a) (GNS.vacuum R) := by
  have hs : Entropy.PulseWord.Algebra.Apart (algebra R T a) (Edge.localAlg R (beside T a)) :=
    Edge.strong_locality (Wick.regularFields hμ hR) fun _ hf _ hg _ hx _ hy =>
      separated (hf.2 hx) (hg.2 hy)
  have hc := Bisognano.cyclic_localAlg (Wick.actualPair hR)
    (isOpen_beside T a) (beside_nonempty T a)
  refine ⟨cyclic_region hR T ha, fun x => closure_mono ?_ (hc x)⟩
  rintro _ ⟨A,rfl⟩
  exact ⟨⟨_,hs.symm A.property⟩,rfl⟩

end UniqueCFT.Diamond.Future
end
