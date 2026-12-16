module

public import UniqueCFT.Lattice.Report.Profile.Power
public import UniqueCFT.Lattice.Report.Profile.Mark
public import UniqueCFT.Lattice.Report.Arc.Far.Beyond
import Mathlib.Tactic.Linarith

/-! A marked pair at specified levels has any decay exponent strictly
below the sum of the input energies minus the output energy. The
principal term can be replaced by its full spatial kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D (Site)
open Null Rigidity.Profile
open UniqueCFT.Report.Profile (table)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {b p : ℕ} {a e f r : ℝ}
    {B H Y : Type} [CommRing B] [Algebra ℝ B] [AddCommGroup H] [Module ℝ H]
    {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z}
    {J : V →ₗ[ℝ] Local B Y} {U : W →ₗ[ℝ] Local B Y}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
def evaluatePair (v : V) (w : W) (l : Z →ₗ[ℝ] ℝ) :
    (V →L[ℝ] W →L[ℝ] Z) →L[ℝ] ℝ :=
  l.toContinuousLinearMap.comp ((ContinuousLinearMap.apply ℝ Z w).comp
    (ContinuousLinearMap.apply ℝ (W →L[ℝ] Z) v))

theorem table_beyond
    (h : Scheme (V := V →L[ℝ] W →L[ℝ] Z) b (Rigidity.Profile.radial (Fin 3)) (coupling A E F) (table L D J U))
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hr : 0 ≤ r) (hm : r < a+e-f) (v : V) (w : W) (l : Z →ₗ[ℝ] ℝ) :
    Beyond r (sample L (l.comp D) (J v) (U w)) := by
  obtain ⟨s,hs,h₁⟩ := exists_between hm
  obtain ⟨K,hK,hb⟩ := UniqueCFT.Report.Profile.far h ha he hf (hr.trans hs.le) h₁
    (evaluatePair v w l)
  exact ⟨s,hs,K,hK,hb⟩

theorem table_error
    (h : Scheme (V := V →L[ℝ] W →L[ℝ] Z) b (Rigidity.Profile.radial (Fin 3)) (coupling A E F) (table L D J U))
    (r : ℝ) (v : V) (w : W) (l : Z →ₗ[ℝ] ℝ) :
    Beyond r (fun z => sample L (l.comp D) (J v) (U w) z -
      l (Rigidity.Profile.kernel (V := V →L[ℝ] W →L[ℝ] Z) b (coupling A E F) (table L D J U) (realPoint z) v w)) := by
  obtain ⟨K,hK,hb⟩ := h.integer_read_error (r+1) (evaluatePair v w l)
  exact ⟨r+1,lt_add_one _,K,hK,hb⟩

end UniqueCFT.Report.Arc.Far
end
