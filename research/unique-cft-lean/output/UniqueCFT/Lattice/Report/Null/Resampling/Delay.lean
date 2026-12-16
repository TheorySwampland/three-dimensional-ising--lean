module

public import UniqueCFT.Lattice.Report.Null.Translate
public import UniqueCFT.Lattice.Report.Null.Resampling.Nested
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Positivity

/-! A fixed translation can be absorbed by reserving a fixed
number of outer layers of the resampling box. Delay the inner
resampling sequence, leaving the early values unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D TensorProduct Radial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical TensorProduct

namespace Rapid

variable {A E : Type} [CommRing A] [AddCommGroup E] [Module A E]
    {F : Rapid A E} {P : ℕ → Module.End A E}

theorem delayed_by {u : ℕ → E} (h : u ∈ F.sequences) (x : E) (r : ℕ) :
    (fun k => if k < r then x else u (k-r)) ∈ F.sequences := by
  induction r with
  | zero => simpa only [Nat.not_lt_zero,ite_false,Nat.sub_zero] using h
  | succ r ih =>
    have he : (fun k => if k < r+1 then x else u (k-(r+1))) =
        delay E x (fun k => if k < r then x else u (k-r)) := by
      funext k
      cases k with
      | zero => exact ite_eq_left (Nat.succ_pos _)
      | succ k => simp only [delay,Nat.succ_lt_succ_iff,Nat.succ_sub_succ_eq_sub]
    rw [he]
    exact F.delayed x _ ih

theorem kernel_translate (hp : F.Preserves P) (T : Module.End A E)
    (ht : F.Preserves (fun _ => T)) (r : ℕ)
    (he : ∀ k m : ℕ, r+k ≤ m → ∀ x, P m (T (P k x)) = P m (T x))
    {x : E} (hx : x ∈ F.kernel P) : T x ∈ F.kernel P := by
  let v := fun m => if m < r then x else P (m-r) x
  have h : v ∈ F.sequences := delayed_by (F := F)
    (show (fun k => P k x) ∈ F.sequences from hx) x r
  have hu := hp _ (ht _ h)
  have hh : (fun m => P m (T (v m))) = (fun m => P m (T x)) := by
    funext m
    by_cases hm : m < r
    · simp only [v,ite_eq_left hm]
    simp only [v,ite_eq_right hm]
    exact he _ _ (Nat.add_sub_of_le (le_of_not_gt hm)).le x
  change (fun m => P m (T x)) ∈ F.sequences
  rw [← hh]
  exact hu

end Rapid

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem shiftA_preserves (A Y : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (i : Site) : ((localRapid Y).tensor A).Preserves (fun _ => shiftA A Y i) := by
  intro u hu l
  simp only [shiftA,coefficient_baseChange]
  intro d p
  obtain ⟨C,hC,hc⟩ := (hu l) d p
  let B := 2*(1+(latticeRadius i:ℝ))^p
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B*C,mul_nonneg hB hC,fun n z => ?_⟩
  have hh : (1+(n:ℝ))^d * gauge p (coefficient l (u n)) ≤ C := by
    have hp : 0 < (1+(n:ℝ))^d := by positivity
    apply (le_div_iff₀' hp).mp
    exact gauge_le _ _ (div_nonneg hC hp.le) (fun z => (le_div_iff₀' hp).mpr (hc n z))
  apply (mul_le_mul_of_nonneg_left ((gauge_bound p _ z).trans (shiftMap_bound i _ p))
    (by positivity : 0 ≤ (1+(n:ℝ))^d)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh hB

end UniqueCFT.Report.Null
end
