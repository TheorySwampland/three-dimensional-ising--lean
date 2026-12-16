module

public import UniqueCFT.Lattice.Report.CellUpdate
public import UniqueCFT.Lattice.Report.Projection.Bracket

/-! Each fine site belongs to exactly one centered cell. The
translated changes of finitely many cell readings therefore give a
summable series on the fine lattice, with an exact regrouping. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Response.Block

open QFTModel.Ising3D Radial
open scoped Classical

variable {n : ℕ} {A : Type} [Fintype A] {w : Weight} {r C : ℝ}

def siteIndex (hn : 0 < n) : Site ≃ Site × Index n where
  toFun j := (owner n j,(Formula.offset n (owner n j)).symm ⟨j,owner_mem hn j⟩)
  invFun p := p.2.val + n • p.1
  left_inv j := sub_add_cancel j _
  right_inv p := by
    obtain ⟨i,k⟩ := p
    have ho : owner n (k.val + n • i) = i := owner_eq hn (Formula.offset n i k).property
    exact Prod.ext ho (Subtype.ext (show k.val + n • i - n • owner n (k.val + n • i) = k.val by
      rw [ho,add_sub_cancel_right]))

theorem sum_by_index (hn : 0 < n) {g : Site → ℝ}
    (hg : ∀ k : Index n, Summable (fun i : Site => g (k.val + n • i))) :
    Summable g ∧ (∑' j : Site, g j) = ∑ k : Index n, ∑' i : Site, g (k.val + n • i) := by
  let e : Index n × Site ≃ Site := (Equiv.prodComm _ _).trans (siteIndex hn).symm
  have hs : Summable (g ∘ e) := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun k => (hg k).norm,(hasSum_fintype _).summable⟩
  refine ⟨e.summable_iff.mp hs,?_⟩
  exact (e.tsum_eq g).symm.trans (hs.tsum_prod.trans (tsum_fintype _))

theorem sum_by_bracket (hn : 0 < n) (a : A) (x : Site → A)
    {f : Index n → (Site → A) → ℝ} {g : Site → ℝ} (hw : w.value^2*r < 1)
    (hf : ∀ k, Projection.Decay r C (f k))
    (he : ∀ (k : Index n) (i : Site), g (k.val + n • i) = Projection.change a (f k) i x) :
    (∑' j : Site, g j) = ∑ k : Index n, read w x (Projection.bracket w a (f k)) := by
  have hs (k : Index n) : Summable (fun i : Site => g (k.val + n • i)) :=
    ((hf k).change_summable a x).congr fun i => (he k i).symm
  rw [(sum_by_index hn hs).2]
  exact Finset.sum_congr rfl fun k _ =>
    (tsum_congr (he k)).trans ((hf k).read_bracket hw a x).symm

end UniqueCFT.Report.Response.Block
end
