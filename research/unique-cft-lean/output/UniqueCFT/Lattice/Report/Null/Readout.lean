module

public import UniqueCFT.Lattice.Report.Null.Marker
import Mathlib.Tactic.Abel

/-! Lift the left spectral coordinate one order at a time. First
extend its error on invisible readings. The resulting intertwining
error vanishes on the old invisible subspace to one higher order, so
the reduced inverse corrects it without spoiling that cancellation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module A E]
    [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    {B : Base A} {D : Mode A E N H} {P : System B D} {Q : Regular P} {k : ℕ}

private structure Row (Q : Regular P) (k : ℕ) where
  L : E →ₗ[A] H
  C : H →ₗ[A] H
  good : Q.good L
  Lbase : B.Small 1 (L - D.m)
  Cbase : B.Small 1 (C - D.value • LinearMap.id)
  invisible : B.Small k (L.comp P.σ)
  defect : B.Small k (L.comp P.R - C.comp L)

private theorem row_first (Q : Regular P) : Nonempty (Row Q 1) := by
  refine ⟨⟨D.m,D.value • LinearMap.id,Q.base,?_,?_,?_,?_⟩⟩
  · intro x; simp only [sub_self,LinearMap.zero_apply,Submodule.zero_mem]
  · intro x; simp only [sub_self,LinearMap.zero_apply,Submodule.zero_mem]
  · intro n
    simpa only [LinearMap.comp_apply,LinearMap.sub_apply,map_sub,D.kill,sub_zero] using
      B.push D.m (P.lift n)
  intro x
  simpa only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    map_sub,D.eigen] using B.push D.m (P.near x)

private theorem correct_invisible (u : Row Q k) (hk : 1 ≤ k) :
    ∃ L, Q.good L ∧ B.Small 1 (L - D.m) ∧ B.Small (k+1) (L.comp P.σ) ∧
      B.Small k (L.comp P.R - u.C.comp L) := by
  obtain ⟨J,hq,hj,he⟩ := Q.extend u.good u.invisible
  refine ⟨u.L-J,Q.sub u.good hq,?_,?_,?_⟩
  · rw [sub_right_comm]
    exact u.Lbase.sub (hj.weaken hk)
  · intro n
    have hh := hj.push (P.lift n)
    rw [add_comm 1 k,LinearMap.sub_apply,map_sub,he] at hh
    have ht := (B.layer H _).neg_mem hh
    rw [neg_sub] at ht
    exact ht
  intro x
  have hh := (u.defect.sub ((hj.pre P.R).sub (hj.post u.C))) x
  simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub] at hh ⊢
  rw [sub_sub_sub_comm]
  exact hh

private theorem defect_invisible {L : E →ₗ[A] H} {C : H →ₗ[A] H}
    (hl : B.Small (k+1) (L.comp P.σ)) (hd : B.Small k (L.comp P.R - C.comp L))
    {x : E} (hx : x ∈ LinearMap.range D.incl) :
    (L.comp P.R - C.comp L) x ∈ B.layer H (k+1) := by
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨j,hj⟩ := P.invariant n
  let δ := L.comp P.R - C.comp L
  have hh : δ (P.σ n) ∈ B.layer H (k+1) := by
    change L (P.R (P.σ n)) - C (L (P.σ n)) ∈ _
    rw [← hj]
    exact (B.layer H _).sub_mem (hl j) (B.push C (hl n))
  have ht : δ (P.σ n - D.incl n) ∈ B.layer H (k+1) := by
    rw [add_comm k]
    exact hd.push (P.lift n)
  rw [map_sub] at ht
  exact (Submodule.sub_mem_iff_right _ hh).mp ht

private theorem row_step (u : Row Q k) (hk : 1 ≤ k) : Nonempty (Row Q (k+1)) := by
  obtain ⟨L,hL,hl,hs,hd⟩ := correct_invisible u hk
  let δ := L.comp P.R - u.C.comp L
  let L' := L - δ.comp D.G
  let C' := u.C + δ.comp D.U
  have hd' : B.Small k δ := hd
  have hi {x} (hx : x ∈ LinearMap.range D.incl) : δ x ∈ B.layer H (k+1) :=
    defect_invisible hs hd hx
  have hl' : B.Small 1 (L' - D.m) := by
    unfold L'
    rw [sub_right_comm]
    exact hl.sub ((hd'.pre D.G).weaken hk)
  have hc' : B.Small 1 (C' - D.value • LinearMap.id) := by
    unfold C'
    rw [add_sub_right_comm]
    exact u.Cbase.add ((hd'.pre D.U).weaken hk)
  have hδ : Q.good δ := Q.sub (Q.forward hL) (Q.matrix hL u.C)
  refine ⟨⟨L',C',Q.sub hL (Q.inverse hδ),hl',hc',?_,?_⟩⟩
  · intro n
    have hh := hd'.push (B.push D.G (P.lift n))
    change δ (D.G (P.σ n - D.incl n)) ∈ _ at hh
    rw [add_comm 1 k,map_sub,map_sub] at hh
    exact (B.layer H _).sub_mem (hs n)
      ((Submodule.sub_mem_iff_left _ (hi (D.preserve n))).mp hh)
  intro x
  have ht : L' (P.R x) - C' (L' x) =
      -δ (D.G (D.r x - D.value • x) - (x - D.U (D.m x))) -
      δ (D.G (P.R x - D.r x)) +
      (u.C - D.value • LinearMap.id : H →ₗ[A] H) (δ (D.G x)) -
      δ (D.U (L' x - D.m x)) := by
    have he : δ x = L (P.R x) - u.C (L x) := rfl
    simp only [L',C',LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.id_apply,LinearMap.comp_apply,map_sub,map_smul]
    rw [he]
    abel
  change L' (P.R x) - C' (L' x) ∈ _
  rw [ht]
  have h₁ := hd'.push (B.push D.G (P.near x))
  have h₂ := hd'.push (B.push D.U (hl' x))
  rw [add_comm 1 k] at h₁ h₂
  let X := B.layer H (k+1)
  exact X.sub_mem (X.add_mem (X.sub_mem (X.neg_mem (hi (D.left x))) h₁)
    (u.Cbase.push (hd' _))) h₂

theorem Regular.exists_readout (Q : Regular P) :
    ∃ q : Readout P, Q.good q.L := by
  have hr (j : ℕ) : Nonempty (Row Q (j+1)) := by
    induction j with
    | zero => exact row_first Q
    | succ j ih => exact row_step ih.some (Nat.succ_pos _)
  obtain ⟨u⟩ := hr B.order
  have hs := (u.invisible.weaken (Nat.le_succ _)).order_eq_zero
  have he := (u.defect.weaken (Nat.le_succ _)).order_eq_zero
  refine ⟨⟨u.L,u.C,u.Lbase,u.Cbase,fun n => LinearMap.congr_fun hs n,?_⟩,u.good⟩
  exact fun x => sub_eq_zero.mp (LinearMap.congr_fun he x)

end UniqueCFT.Report.Null
end
