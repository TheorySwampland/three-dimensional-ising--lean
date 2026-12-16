module

public import UniqueCFT.Lattice.Strip.Window.Single.Correction
public import UniqueCFT.Lattice.Strip.Window.Single.Coupling
public import UniqueCFT.Lattice.Strip.Window.GermMultiply
public import UniqueCFT.Entropy.Kosaki.GermSup

/-! Prediction and scalar multiplication on the single time-zero
plane Hilbert space, realized on the actual magnetic coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open UniqueCFT.Transfer (germSpace)
open Coupling (law globalGerm localGerm_le localGerm_le_globalGerm limit_law)
open Likelihood (sample sample_law planarPoint)

def region (μ : FieldLaw) (U : Set ℂ) : Submodule ℝ (Plane μ) :=
  (germSpace μ U).comap (germSpace μ Set.univ).subtype

instance (μ : FieldLaw) (U : Set ℂ) : (region μ U).HasOrthogonalProjection := by
  have hc : IsClosed (region μ U : Set (Plane μ)) :=
    (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := μ.toMeasure)
      (localGerm_le U)).preimage continuous_subtypeVal
  have : CompleteSpace (region μ U) := hc.completeSpace_coe
  infer_instance

variable {g : TemperedField → ℝ} {μ : FieldLaw}

/-- Bounded multiplication on the entire plane germ. -/
def multiply (hm : Measurable[globalGerm] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |g x| ≤ C) : Plane μ →L[ℝ] Plane μ :=
  let h := Germ.exists_mul (hm.mono (localGerm_le Set.univ) le_rfl) hb
  let A := Classical.choose h
  let P := germSpace μ Set.univ
  (A.comp P.subtypeL).codRestrict P (fun x =>
    Germ.mul_adapted hm (Classical.choose_spec h) x.property)

theorem multiply_ae (hm : Measurable[globalGerm] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |g x| ≤ C) (v : Plane μ) :
    (multiply hm hb v).val =ᵐ[μ.toMeasure] fun x => g x * v.val x :=
  Classical.choose_spec (Germ.exists_mul (hm.mono (localGerm_le Set.univ) le_rfl) hb) v.val

theorem multiply_embed (hm : Measurable[globalGerm] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |g x| ≤ C) (v : Plane μ) :
    embed μ (multiply hm hb v) =ᵐ[law μ] fun z => g z.1 * embed μ v z := by
  have hx := limit_law μ
  have h₁ : embed μ (multiply hm hb v) =ᵐ[law μ]
      fun z => g z.1 * v.val z.1 :=
    (Lp.coeFn_compMeasurePreserving _ hx).trans
      (hx.quasiMeasurePreserving.ae_eq_comp (multiply_ae hm hb v))
  have h₂ : embed μ v =ᵐ[law μ] fun z => v.val z.1 := Lp.coeFn_compMeasurePreserving _ hx
  filter_upwards [h₁, h₂] with z hz hz'
  rw [hz, hz']

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    (r : UniqueCFT.Transfer.Realization ν p a μ) {S V : ℕ → Finset PlaneSite}
    (hs : ∀ n, S n ⊆ V n) (hV : Germ.Exhausts a V)
    (s : ∀ n, Patch (S n)) {U : Set ℂ}

theorem patchRecord (n : ℕ) :
    Update.retainedSpace (s n).divide (chart ν (hs n)) (draw ν (sample_law r n) (V n)) =
      recordSpace (law μ) (Germ.measurable_read r.measure (fun j => V j \ (s j).sites) n) := by
  apply Update.recordSpace_equiv _ _ (kept (s n) (hs n))
  exact fun z => kept_read ν (hs n) (s n) (sample r n z)

include hV in
theorem patchLimit (hc : Narrow.CurveCover (frontier U))
    (he : ∀ᶠ n in atTop, ∀ i, i ∈ (s n).sites ↔ planarPoint (a n) i ∈ U) :
    GermLimit (embed μ) (region μ Uᶜ) (fun n =>
      Update.retainedSpace (s n).divide (chart ν (hs n)) (draw ν (sample_law r n) (V n))) := by
  have h : Germ.Limit r.measure (limit_law μ) (germSpace μ Uᶜ) (fun n => V n \ (s n).sites) :=
    Germ.limit_of_spin r (hV.limit_compl (S := fun n => (s n).sites) r hc he)
  have hle : germSpace μ Uᶜ ≤ germSpace μ Set.univ :=
    lpMeas_mono _ (localGerm_le_globalGerm _)
  let : ((germSpace μ Uᶜ).comap (germSpace μ Set.univ).subtype).HasOrthogonalProjection :=
    inferInstanceAs (region μ Uᶜ).HasOrthogonalProjection
  apply Update.germLimit_congr (funext (patchRecord r hs s))
  intro f x hx
  exact GermLimit.compress h hle (u := f) (x := x) hx

end Single

end UniqueCFT.StripWindow
end
