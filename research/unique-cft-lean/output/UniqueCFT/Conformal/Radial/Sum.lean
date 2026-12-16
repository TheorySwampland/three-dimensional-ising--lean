module

public import UniqueCFT.Conformal.Radial.Residual
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Absolute convergence of the mode coefficients, and removal of
the square-root cutoff by dominated convergence for the residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional.Averages

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hs : IsScaleCovariant μ Δ}
    {h : LocalFunctional μ F ρ} {M : LowModes hs} (A : h.Averages hμ M r)
    {w : ℕ → Space μ}

def total (w : ℕ → Space μ) (d : ℝ) :=
  ∑' m : ℕ, (packetRadius m)^d • A.value d (w m)

private theorem sum_packet (h : LocalFunctional μ F ρ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (N : ℕ) (w : ℕ → Space μ) :
    HasSum (fun m => if m < Nat.sqrt N then h.packet hμ hs N m (w m) else 0)
      (h.table hμ hs N w) := by
  let f := fun m => if m < Nat.sqrt N then h.packet hμ hs N m (w m) else 0
  have he : h.table hμ hs N w = ∑ m ∈ Finset.range (Nat.sqrt N), f m :=
    Finset.sum_congr rfl fun _ hm => (ite_eq_left (Finset.mem_range.mp hm)).symm
  rw [he]
  exact hasSum_sum_of_ne_finset_zero fun _ hm => ite_eq_right (mt Finset.mem_range.mpr hm)

variable [CompleteSpace F]

theorem summable (hw : Decays w) {d : ℝ} (hd : d ∈ M.levels) :
    Summable (fun m => (packetRadius m)^d • A.value d (w m)) :=
  Summable.of_norm_bounded ((show Summable _ from hw).mul_left (A.C d))
    (fun m => A.coefficient hd m (w m))

theorem sum_volume (hw : Decays w) (N : ℕ) :
    HasSum (fun m => A.volume N m (w m))
      (∑ d ∈ M.levels, (N:ℝ)^(3-d) • A.total w d) :=
  hasSum_sum (f := fun d m => (N:ℝ)^(3-d) • ((packetRadius m)^d • A.value d (w m)))
    fun _ hd => (A.summable hw hd).hasSum.const_smul _

theorem sum_residual (hw : Decays w) (N : ℕ) :
    ∑' m : ℕ, A.residual N m (w m) =
      h.table hμ hs N w - ∑ d ∈ M.levels, (N:ℝ)^(3-d) • A.total w d :=
  ((sum_packet h hμ hs N w).sub (A.sum_volume hw N)).tsum_eq

theorem table_limit (hcf : IsConformalField μ Δ) {L : LowModes hcf.1}
    (B : h.Averages hμ L r) (hr : 0 < r) (hr' : r ≤ ρ) (hw : Decays w) :
    Tendsto (fun N : ℕ => h.table hμ hcf.1 N w -
      ∑ d ∈ L.levels, (N:ℝ)^(3-d) • B.total w d) atTop (𝓝 0) := by
  obtain ⟨T,hT⟩ := h.bounded (r+2)
  have hsum := (show Summable _ from hw).mul_left (‖T‖ * (r⁻¹)^3 + B.cost)
  have he := tendsto_tsum_of_dominated_convergence
    (f := fun N m => B.residual N m (w m)) (g := fun _ => 0)
    hsum (fun m => B.vanishes hcf hT hr hr' m (w m))
    ((B.dominates hcf hT hr hr').mono fun _ hN m => hN m (w m))
  simpa only [B.sum_residual hw,tsum_zero] using he

end UniqueCFT.Radial.LocalFunctional.Averages
end
