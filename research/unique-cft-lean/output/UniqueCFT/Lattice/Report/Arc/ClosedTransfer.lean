module

public import UniqueCFT.Lattice.Report.Null.Resampling.Nested
public import UniqueCFT.Lattice.Report.Null.RapidMap
public import UniqueCFT.Lattice.Report.Arc.Balance
import Mathlib.Tactic.Positivity

/-! A continuous posterior preserving the nested box identity acts
on the invisible quotient. The fine reindexing does not weaken the
uniform rate of decay. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]

theorem fast_reindex {u : ℕ → Local A Y} (h : u ∈ ((localRapid Y).tensor A).sequences)
    {r : ℕ → ℕ} (hr : ∀ m, m ≤ r m) :
    (fun m => u (r m)) ∈ ((localRapid Y).tensor A).sequences := by
  refine ((localRapid Y).tensor_iff A).mpr fun l => ?_
  have hu : (fun m => coefficient l (u m)) ∈ fast Y :=
    ((localRapid Y).tensor_iff A).mp h l
  intro d p
  obtain ⟨C,hC,hc⟩ := hu d p
  refine ⟨C,hC,fun m z => ?_⟩
  have := z.positive
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr (hr m)) _) d)
    (by positivity)) (hc (r m) z)

variable [Fintype Y] (B : Null.Base A) (w : Weight) (a : Y)
    (q u : A ⊗[ℝ] Space Y) {n : ℕ}

theorem extended_of_project {R : Module.End A (Local A Y)}
    (hR : let _ := localTopology Y; ContinuousRows R)
    (hn : 0 < n)
    (h : ∀ m f, Resampling.project B w a u m (R f) =
      Resampling.project B w a u m (R (Resampling.project B w a q (n*m) f)))
    {f : Local A Y} (hf : f ∈ Resampling.extended B w a q) :
    R f ∈ Resampling.extended B w a u := by
  have ht : (fun m => Resampling.project B w a q (n*m) f) ∈
      ((localRapid Y).tensor A).sequences :=
    fast_reindex (u := fun j => Resampling.project B w a q j f)
      (r := fun m => n*m) hf (fun _ => Nat.le_mul_of_pos_left _ hn)
  have hu := ContinuousRows.preserves (R := R) hR _ ht
  have hv := Resampling.project_preserves B w a u _ hu
  change (fun m => Resampling.project B w a u m (R f)) ∈ ((localRapid Y).tensor A).sequences
  rw [show (fun m => Resampling.project B w a u m (R f)) = (fun m => Resampling.project B w a u m (R (Resampling.project B w a q (n*m) f))) from funext fun m => h m f]
  exact hv

end UniqueCFT.Report.Arc
end
