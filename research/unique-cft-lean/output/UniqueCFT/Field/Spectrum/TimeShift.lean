module

public import UniqueCFT.Field.Spectrum.Minkowski
public import UniqueCFT.Field.Coupling.Shift

/-! Simultaneous translation of an ordered Euclidean word gives the
same time-shift test used by OS II and the same measure-preserving
pullback used on the space of field samples. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {n : ℕ} {t : ℝ}

theorem timeVec_zero (t : ℝ) : timeShiftVec 2 t 0 = t := by simp [timeShiftVec]

theorem shift_support (f : RealTest) (a x : Point 2) :
    x ∈ tsupport (⇑(GNS.shift a f)) ↔ x-a ∈ tsupport (⇑f) := by
  change x ∈ tsupport (⇑f ∘ ⇑(Homeomorph.subRight a)) ↔ _
  rw [tsupport_comp_eq_preimage]
  rfl

def shiftWord (ht : 0 ≤ t) (u : OrderedTest n) : OrderedTest n where
  f i := GNS.shift (timeShiftVec 2 t) (u.f i)
  compact i := (u.compact i).comp_homeomorph (Homeomorph.subRight (timeShiftVec 2 t))
  positive i x hx := by
    have h := u.positive i _ ((shift_support _ _ _).mp hx)
    rw [Pi.sub_apply, timeVec_zero] at h
    exact ht.trans_lt (sub_pos.mp h)
  ordered i j hij x hx y hy := by
    have h := u.ordered i j hij _ ((shift_support _ _ _).mp hx)
      _ ((shift_support _ _ _).mp hy)
    rw [Pi.sub_apply, Pi.sub_apply] at h
    exact (sub_lt_sub_iff_right _).mp h

theorem shiftWord_product (ht : 0 ≤ t) (u : OrderedTest n) :
    product (shiftWord ht u) = timeShiftSchwartzNPoint (d := 2) t (product u) := by
  apply SchwartzMap.ext
  intro x
  rw [product_apply, timeShiftSchwartzNPoint_apply, product_apply]
  rfl

theorem shiftWord_eval (ht : 0 ≤ t) (u : OrderedTest n) (ω : TemperedField) :
    (shiftWord ht u).eval ω = u.eval (Coupling.shift (timeShiftVec 2 t) ω) := rfl

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a μ)

def sampleShift (t : ℝ) : Lp ℂ 2 μ.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 μ.toMeasure :=
  Lp.compMeasurePreservingₗᵢ ℂ (Coupling.shift (timeShiftVec 2 t))
    (Coupling.shift_preserving hμ _)

theorem sampleShift_vector (ht : 0 ≤ t) (u : OrderedTest n) :
    sampleShift hμ t (u.vector hμ) = (shiftWord ht u).vector hμ := by
  apply Lp.ext
  have hτ := Coupling.shift_preserving hμ (timeShiftVec 2 t)
  exact ((Lp.coeFn_compMeasurePreserving (u.vector hμ) hτ).trans
    (hτ.quasiMeasurePreserving.ae_eq_comp (u.vector_ae hμ))).trans
      ((shiftWord ht u).vector_ae hμ).symm

theorem Pair.translation_time {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)
    (r : ℝ) (ψ : Test 2 n) :
    translation R (timeShiftVec 2 r) (h.joint n ψ) =
      h.joint n (timeShiftSchwartzNPoint (d := 2) r ψ) := by
  rw [h.translation_joint]
  rfl

end UniqueCFT.GNS.Spectrum.Wick
end
