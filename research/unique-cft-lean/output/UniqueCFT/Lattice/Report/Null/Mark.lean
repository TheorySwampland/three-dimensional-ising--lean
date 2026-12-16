module

public import UniqueCFT.Lattice.Report.Null.Readout
import Mathlib.Tactic.Abel

/-! Construct the marking after the left readout is exact. The
intertwining error is recorded with a witness in the deformed invisible
module. Each correction improves the section and the witness by one
order simultaneously. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {B : Base A} {D : Mode A E N H} {P : System B D} {q : Readout P} {k : ℕ}

private structure Marking (q : Readout P) (k : ℕ) where
  M : H →ₗ[A] E
  W : H →ₗ[A] N
  near : B.Small 1 (M - D.U)
  section_error : B.Small k (q.L.comp M - LinearMap.id)
  defect : B.Small k (P.R.comp M - M.comp q.C - P.σ.comp W)

private theorem marking_first (q : Readout P) : Nonempty (Marking q 1) := by
  let W := D.proj.comp (D.r.comp D.U - D.value • D.U)
  refine ⟨⟨D.U,W,?_,?_,?_⟩⟩
  · intro y
    simp only [sub_self,LinearMap.zero_apply,Submodule.zero_mem]
  · intro y
    simpa only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,D.section_eq] using
      q.Lbase (D.U y)
  intro y
  have e : D.incl (W y) = D.r (D.U y) - D.value • D.U y := D.retract_range (D.mark y)
  have h := (B.layer E 1).sub_mem ((B.layer E 1).sub_mem (P.near (D.U y))
    (B.push D.U (q.Cbase y))) (P.lift (W y))
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_sub,map_smul,e] at h ⊢
  convert h using 1
  abel

private theorem correct_section (u : Marking q k) (hk : 1 ≤ k) :
    ∃ M, B.Small 1 (M-D.U) ∧ B.Small (k+1) (q.L.comp M - LinearMap.id) ∧
      B.Small k (P.R.comp M - M.comp q.C - P.σ.comp u.W) := by
  let F := q.L.comp u.M - LinearMap.id
  let J := D.U.comp F
  have hj : B.Small k J := u.section_error.post D.U
  refine ⟨u.M - J,?_,?_,?_⟩
  · rw [sub_right_comm]
    exact u.near.sub (hj.weaken hk)
  · intro y
    have h := (B.layer H _).neg_mem (q.Lbase.push (B.push D.U (u.section_error y)))
    simp only [J,F,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,D.section_eq,
      map_sub] at h ⊢
    convert h using 1
    abel
  intro y
  have h := (u.defect.sub ((hj.post P.R).sub (hj.pre q.C))) y
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,map_sub] at h ⊢
  convert h using 1
  abel

private theorem mark_defect {M : H →ₗ[A] E} {W : H →ₗ[A] N}
    (hs : B.Small (k+1) (q.L.comp M - LinearMap.id))
    (hd : B.Small k (P.R.comp M - M.comp q.C - P.σ.comp W)) :
    B.Small (k+1) (D.m.comp (P.R.comp M - M.comp q.C - P.σ.comp W)) := by
  let Y := P.R.comp M - M.comp q.C - P.σ.comp W
  intro y
  have ht : q.L (Y y) ∈ B.layer H (k+1) := by
    have h := (B.layer H _).sub_mem (B.push q.C (hs y)) (hs (q.C y))
    simp only [Y,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
      q.Lσ,q.LR,sub_zero] at h ⊢
    convert h using 1
    abel
  have hx : q.L (Y y) - D.m (Y y) ∈ B.layer H (k+1) := q.Lbase.push (hd y)
  exact (Submodule.sub_mem_iff_right _ ht).mp hx

private theorem marking_step (u : Marking q k) (hk : 1 ≤ k) : Nonempty (Marking q (k+1)) := by
  obtain ⟨M,hm,hs,hd⟩ := correct_section u hk
  let Y := P.R.comp M - M.comp q.C - P.σ.comp u.W
  let T := (D.r.comp D.G - D.value • D.G) - (LinearMap.id - D.U.comp D.m)
  let Z := D.proj.comp (T.comp Y)
  let M' := M - D.G.comp Y
  have hy : B.Small k Y := hd
  have hz : B.Small k Z := (hy.post T).post D.proj
  have he (y : H) : D.incl (Z y) = T (Y y) := D.retract_range (D.right (Y y))
  refine ⟨⟨M',u.W-Z,?_,?_,?_⟩⟩
  · unfold M'
    rw [sub_right_comm]
    exact hm.sub ((hy.post D.G).weaken hk)
  · intro y
    have h := (B.layer H _).sub_mem (hs y) (q.Lbase.push (B.push D.G (hy y)))
    simp only [M',LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub,
      D.reduced,sub_zero] at h ⊢
    rw [sub_right_comm]
    exact h
  intro y
  have ht : P.R (M' y) - M' (q.C y) - P.σ ((u.W-Z : H →ₗ[A] N) y) =
      D.U (D.m (Y y)) + (P.σ (Z y) - D.incl (Z y)) -
      (P.R (D.G (Y y)) - D.r (D.G (Y y))) + D.G (Y (q.C y - D.value • y)) := by
    rw [he]
    have hY : P.R (M y) - M (q.C y) - P.σ (u.W y) = Y y := rfl
    simp only [T,M',LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.smul_apply,map_sub,map_smul]
    rw [← hY]
    abel
  change P.R (M' y) - M' (q.C y) - P.σ ((u.W-Z : H →ₗ[A] N) y) ∈ _
  rw [ht]
  have h₁ := B.push D.U (mark_defect hs hd y)
  have h₂ := P.lift.push (hz y)
  have h₃ := P.near.push (B.push D.G (hy y))
  have h₄ := B.push D.G (hy.push (q.Cbase y))
  rw [add_comm 1 k] at h₄
  let X := B.layer E (k+1)
  exact X.add_mem (X.sub_mem (X.add_mem h₁ h₂) h₃) h₄

theorem Readout.exists_mark (q : Readout P) : ∃ m : Marker P, m.toReadout = q := by
  have hr (j : ℕ) : Nonempty (Marking q (j+1)) := by
    induction j with
    | zero => exact marking_first q
    | succ j ih => exact marking_step ih.some (Nat.succ_pos _)
  obtain ⟨u⟩ := hr B.order
  have hs := (u.section_error.weaken (Nat.le_succ _)).order_eq_zero
  have hd := (u.defect.weaken (Nat.le_succ _)).order_eq_zero
  refine ⟨⟨q,u.M,u.near,fun y => sub_eq_zero.mp (LinearMap.congr_fun hs y),?_⟩,rfl⟩
  exact fun y => ⟨u.W y,(sub_eq_zero.mp (LinearMap.congr_fun hd y)).symm⟩

theorem Regular.exists_marker (Q : Regular P) : ∃ m : Marker P, Q.good m.L := by
  obtain ⟨q,hq⟩ := Q.exists_readout
  obtain ⟨m,hm⟩ := q.exists_mark
  refine ⟨m,?_⟩
  rwa [hm]

theorem System.marker (P : System B D) : Nonempty (Marker P) := by
  obtain ⟨m,_⟩ := P.unrestricted.exists_marker
  exact ⟨m⟩

end UniqueCFT.Report.Null
end
