module

public import UniqueCFT.Lattice.Report.Arc.RowValue

/-! A regular sequence of rows yields a continuous linear endomorphism
of rapidly localized readings. Its local finite-test tail has the
same threshold as the successive-row estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Regular

open QFTModel.Ising3D Filter Null
open scoped Classical Topology

local instance (priority := high) (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

variable {Y : Type} (a : Y) {M : ℕ} {F : Row Y} (h : Regular M F)

def operator (h : Regular M F) : Module.End ℝ ↥(localized Y) where
  toFun f := ⟨rowValue a F f,fun p => by
    obtain ⟨q,K,hK,hp⟩ := h.probe_bound a p
    exact ⟨K*Null.gauge q f,mul_nonneg hK (apply_nonneg _ _),hp f⟩⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    funext x
    refine tendsto_nhds_unique (h.anchor_limit a (f+g) x)
      (((h.anchor_limit a f x).add (h.anchor_limit a g x)).congr fun j => ?_)
    rw [Submodule.coe_add,map_add]
  map_smul' := by
    intro c f
    apply Subtype.ext
    funext x
    refine tendsto_nhds_unique (h.anchor_limit a (c • f) x)
      (((h.anchor_limit a f x).const_smul c).congr fun j => ?_)
    rw [Submodule.coe_smul_of_tower,map_smul]

theorem operator_limit : Limit M F (h.operator a) := by
  refine ⟨continuous_of_gauge _ ?_,h.row_tendsto a,?_⟩
  · intro p
    obtain ⟨q,K,hK,hp⟩ := h.probe_bound a p
    exact ⟨q,K,fun f => gauge_le p _ (mul_nonneg hK (apply_nonneg _ _)) (hp f)⟩
  intro p
  obtain ⟨C,hC,hc⟩ := h.decay (p+2)
  refine ⟨C*∑' k, spare k,mul_nonneg hC (tsum_nonneg spare_pos),?_⟩
  intro j m hj x e f hl hb
  exact row_tail e (h.anchor_limit a f x)
    (fun k hk y z => hc k m (hj.trans hk) x y z f.val hl hb)

include h a in
theorem exists_limit : ∃ G : Module.End ℝ ↥(localized Y), Limit M F G :=
  ⟨h.operator a,h.operator_limit a⟩

end UniqueCFT.Report.Arc.Regular
end
