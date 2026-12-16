module

public import UniqueCFT.Lattice.Report.Lift.FiniteBack
public import UniqueCFT.Lattice.Report.Speed.Residue

/-! A fine record in any finite collection of complete blocks is
equivalently an array of tables. This is an exact finite change of
variables, valid also for a signed central insertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Response.Block
open scoped Classical

variable {A : Type} {n : ℕ} (hn : 0 < n) (O : Finset Site)

def cellIndex (hn : 0 < n) (O : Finset Site) : (↥O × Index n) ≃ ↥(cells n O) where
  toFun p := ⟨(Formula.offset n p.1.val p.2).val,
    Finset.mem_biUnion.mpr ⟨_,p.1.property,(Formula.offset n p.1.val p.2).property⟩⟩
  invFun z := (⟨owner n z.val,by
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp z.property
    rw [owner_eq hn he]
    exact hj⟩,(siteIndex hn z.val).2)
  left_inv p := by
    obtain ⟨j,k⟩ := p
    have he := congrArg Prod.snd ((siteIndex hn).apply_symm_apply (j.val,k))
    exact Prod.ext (Subtype.ext (owner_eq hn (Formula.offset n j.val k).property)) he
  right_inv z := Subtype.ext ((siteIndex hn).symm_apply_apply z.val)

def cellTable (hn : 0 < n) (O : Finset Site) : (↥(cells n O) → A) ≃ (↥O → Table n A) :=
  (Equiv.arrowCongr (cellIndex hn O).symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

def localTable (z : Site → A) (j : Site) : Table n A :=
  fun k => z (Formula.offset n j k).val

theorem cellTable_eq (a : A) (z : ↥(cells n O) → A) (j : ↥O) :
    cellTable hn O z j = localTable (Update.fill _ a z) j.val := by
  funext k
  have hk := (cellIndex hn O (j,k)).property
  change z (cellIndex hn O (j,k)) = Update.fill _ a z (cellIndex hn O (j,k)).val
  simp only [Update.fill,dite_eq_left hk]

theorem localTable_zero (z : Site → A) :
    localTable (n := n) z 0 = fun k => z k.val := by
  funext k
  change z (k.val + n • (0:Site)) = _
  rw [smul_zero,add_zero]

include hn in
theorem cells_product (f : Site → ℝ) :
    ∏ k ∈ cells n O, f k = ∏ j ∈ O, ∏ k : Index n, f (Formula.offset n j k).val := by
  rw [← Finset.prod_coe_sort (cells n O) f,
    ← Finset.prod_coe_sort O (fun j => ∏ k : Index n, f (Formula.offset n j k).val),
    ← (cellIndex hn O).prod_comp (fun k => f k.val),Fintype.prod_prod_type]
  rfl

variable [Fintype A]

include hn in
theorem cells_sum (a : A) (g : Site → Table n A → ℝ) :
    (∑ z : ↥(cells n O) → A, ∏ j ∈ O, g j (localTable (Update.fill _ a z) j)) =
      ∏ j ∈ O, ∑ t : Table n A, g j t := by
  rw [← Finset.prod_coe_sort O (fun j => ∑ t : Table n A, g j t),
    Fintype.prod_sum (fun j : ↥O => g j.val)]
  refine Fintype.sum_equiv (cellTable hn O) _ _ fun z => ?_
  rw [← Finset.prod_coe_sort O (fun j => g j (localTable (Update.fill _ a z) j))]
  exact Finset.prod_congr rfl fun j _ => by rw [cellTable_eq hn O a]

include hn in
theorem cells_center (hO : 0 ∈ O) (a : A) (g : Site → Table n A → ℝ)
    (F : Table n A → ℝ) :
    (∑ z : ↥(cells n O) → A, (∏ j ∈ O, g j (localTable (Update.fill _ a z) j)) *
      F (localTable (Update.fill _ a z) 0)) =
      (∑ t : Table n A, g 0 t * F t) * ∏ j ∈ O.erase 0, ∑ t : Table n A, g j t := by
  let G := fun j t => g j t * if j = 0 then F t else 1
  have hh (j) (hj : j ∈ O.erase 0) : G j = g j := by
    funext t
    simp [G,(Finset.mem_erase.mp hj).1]
  have h₀ (t) : G 0 t = g 0 t * F t := by simp [G]
  refine Eq.trans ?_ ((cells_sum hn O a G).trans ?_)
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_prod_erase _ (fun j => g j (localTable (Update.fill _ a z) j)) hO,
      ← Finset.mul_prod_erase _ (fun j => G j (localTable (Update.fill _ a z) j)) hO,h₀]
    rw [mul_right_comm]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj => by rw [hh j hj])
  rw [← Finset.mul_prod_erase _ _ hO]
  exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun t _ => h₀ t)
    (Finset.prod_congr rfl fun j hj => by rw [hh j hj])

end UniqueCFT.Report.Lift
end
