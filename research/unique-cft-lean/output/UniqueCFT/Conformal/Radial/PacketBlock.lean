module

public import UniqueCFT.Conformal.Radial.PacketProjection
public import UniqueCFT.Conformal.Radial.Profile
public import UniqueCFT.Lattice.Report.Response.Block.Table
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Positivity

/-! The periodic grid can be centered using the actual half-open
report cells, including even grid lengths with a tie on one face. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter Rigidity.Quadrature Report.Response.Block

variable {N : ℕ}

def centered (i : Fin 3 → Fin N) : Index N :=
  ⟨fun j => if 2*(i j).val < N then ((i j).val:ℤ) else ((i j).val:ℤ) - (N:ℤ),by
    rw [Report.Seam.mem_cell,smul_zero,sub_zero]
    intro j
    split <;> omega⟩

theorem centered_injective (N : ℕ) : Function.Injective (centered (N := N)) := by
  intro i k hik
  funext j
  exact Fin.ext (by
    have hh := congrArg (fun x : Index N => x.val j) hik
    simp only [centered] at hh
    split_ifs at hh <;> omega)

def centerEquiv (N : ℕ) : (Fin 3 → Fin N) ≃ Index N :=
  Equiv.ofBijective centered ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨centered_injective N,by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,cell_card]⟩)

theorem centerEquiv_node (hN : 0 < N) (i : Fin 3 → Fin N) :
    ∃ v : Fin 3 → ℤ, latticePoint (N:ℝ)⁻¹ (centerEquiv N i).val =
      node i + fun j => (v j : ℝ) := by
  have hp : (N:ℝ) ≠ 0 := by positivity
  refine ⟨fun j => if 2*(i j).val < N then 0 else -1,?_⟩
  funext j
  change latticePoint (N:ℝ)⁻¹ (centered i).val j = _
  by_cases h : 2*(i j).val < N
  · simp [latticePoint,centered,node,h,div_eq_inv_mul]
  · simp [latticePoint,centered,node,h,div_eq_inv_mul,mul_add,inv_mul_cancel₀ hp,sub_eq_add_neg]

namespace LocalFunctional

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : LocalFunctional μ F ρ) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ)

theorem packet_centered (hp : h.Periodic hμ) (hN : 0 < N) (m : ℕ) (w : Space μ) :
    h.packet hμ hs N m w = ∑ i : Index N,
      h.value (place hμ hs (latticePoint (N:ℝ)⁻¹ i.val) (packetRadius m/N) w.val) := by
  have hr := div_pos (packetRadius_pos m) (Nat.cast_pos (α := ℝ).mpr hN)
  unfold packet
  refine Fintype.sum_equiv (centerEquiv N) _ _ fun i => ?_
  obtain ⟨v,hv⟩ := centerEquiv_node hN i
  rw [hv]
  simpa only [profile,Real.rpow_zero,inv_one,one_smul] using
    (h.profile_periodic hμ hs hp hr 0 w v (node i)).symm

theorem table_of_block (hρ : 0 < ρ) (hp : h.Periodic hμ) {x : ℕ → Ambient μ}
    (hx : ∀ m, x m ∈ localSpace μ (inside (packetRadius m)))
    (hsum : Summable (fun m => (packetRadius m)^8 * ‖x m‖)) :
    ∃ w : ℕ → Space μ, Decays w ∧ ∀ᶠ N : ℕ in atTop,
      h.table hμ hs N w = ∑ m ∈ Finset.range (Nat.sqrt N),
        ∑ i : Index N, h.value
          (place hμ hs (latticePoint (N:ℝ)⁻¹ i.val) ((N:ℝ)⁻¹) (x m)) := by
  let w := fun m => normalizePacket hμ hs (packetRadius m) (x m)
  refine ⟨w,normalizePacket_decays hμ hs hsum,?_⟩
  filter_upwards [packet_small hρ,eventually_gt_atTop (0:ℕ)] with N hs' hN
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [h.packet_centered hμ hs hp hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (N:ℝ)⁻¹ * packetRadius m = packetRadius m / N := by rw [div_eq_inv_mul]
  have hq : (N:ℝ)⁻¹ * packetRadius m ≤ ρ := he.trans_le (hs' m (Finset.mem_range.mp hm))
  have hu := h.normalize_read hμ hs (hx m) (packetRadius_pos m) (by positivity) hq
    (latticePoint (N:ℝ)⁻¹ i.val)
  rw [he] at hu
  exact hu

end LocalFunctional
end UniqueCFT.Radial
end
