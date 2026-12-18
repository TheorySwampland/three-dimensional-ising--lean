module

public import StressTensor.Separation.Rule
import StressTensor.Detect.Fold
import Mathlib.Data.List.Perm.Basic

/-! In the product of two C₁ readings, four of the sixteen summands
have a common point. After rescaling they give the four summands of C₀.
The other twelve terms are regular. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter UniqueCFT.Radial StressTensor.Separation QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {E : MatrixElement} {D : Set (Point 2)} {l : List (Point 2)}
    {Δ τ : ℝ} {x y z : Point 2}

def BranchLimit (Δ τ : ℝ) (E : MatrixElement) : Prop :=
  ∀ (l : List (Point 2)), 0 ∉ l → l.Nodup → ∀ z w v : Point 2,
    z ≠ 0 → z ∉ l → w ≠ 0 → w ∉ l → radius v = 1 →
    Tendsto (fun r : ℝ => r ^ (2*Δ) * E ((z+r • v)::w::l)) (𝓝[>] 0)
      (𝓝 (if z = w then τ * E l else 0))

private theorem move_pair (he : Separation.Symmetric E) (l : List (Point 2))
    (a b c d : Point 2) : E (l ++ [a,b,c,d]) = E (b::c::a::d::l) := by
  refine he (List.perm_append_comm.trans ?_)
  change (a::b::c::d::l).Perm _
  exact (List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)

private theorem image_ne {x : Point 2} (hx : Chamber x) (i : Fin 4) : act i x ≠ 0 := by
  have h0 : act i 0 = 0 := by ext; simp [act]
  exact ((act_injective i).ne hx.ne_zero).trans_eq h0

private theorem image_avoid (ha : ∀ u ∈ D, ∀ p ∈ l, Apart u p) (hx : x ∈ D) (i : Fin 4) :
    act i x ∉ l := fun h => ha x hx _ h i 0 (act_zero _).symm

private theorem contact_branch (he : Separation.Symmetric E) (hb : BranchLimit Δ τ E)
    (hn : 0 ∉ l) (hl : l.Nodup) (hw : Separation.Window D) (ha : ∀ u ∈ D, ∀ p ∈ l, Apart u p)
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y) (hz : z ∈ remove D x y) (i j : Fin 4) :
    Tendsto (fun r : ℝ => r ^ (2*Δ) * E (l ++ [act i x,act (op i 1) (z+r • axis 0),
      act j z,act (op j 1) y])) (𝓝[>] 0)
      (𝓝 (if j = op i 1 then τ * E (l ++ [act i x,act i y]) else 0)) := by
  let L := act i x :: act (op j 1) y :: l
  have hcx := hw x hx
  have hcy := hw y hy
  have hcz := hw z hz.1
  have hL : 0 ∉ L := by
    simp only [L,List.mem_cons,not_or]
    exact ⟨(image_ne hcx _).symm,(image_ne hcy _).symm,hn⟩
  have hL' : L.Nodup := by
    simp only [L,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨hcx.apart hcy hxy _ _,image_avoid ha hx _⟩,image_avoid ha hy _,hl⟩
  have hz' (g : Fin 4) : act g z ∉ L := by
    simp only [L,List.mem_cons,not_or]
    exact ⟨hcz.apart hcx hz.2.1 _ _,hcz.apart hcy hz.2.2 _ _,image_avoid ha hz.1 _⟩
  have h := hb L hL hL' (act (op i 1) z) (act j z) (act (op i 1) (axis 0))
    (image_ne hcz _) (hz' _) (image_ne hcz _) (hz' _) (by rw [act_radius,radius_axis])
  have heq : (if act (op i 1) z = act j z then τ * E L else 0) =
      (if j = op i 1 then τ * E (l ++ [act i x,act i y]) else 0) := by
    by_cases hj : j = op i 1
    · subst j
      simp only [ite_true,L,op_cancel]
      exact congrArg (τ * ·) (he (List.perm_append_comm (l₁ := [act i x,act i y])))
    have hn' : act (op i 1) z ≠ act j z := fun h => hj (hcz.orbit h).symm
    simp only [hj,hn',ite_false]
  rw [heq] at h
  refine h.congr fun r => ?_
  rw [move_pair he,act_add,act_smul]

theorem fusion_of_branch (he : Separation.Symmetric E) (hb : BranchLimit Δ τ E)
    (hn : 0 ∉ l) (hl : l.Nodup) (hw : Separation.Window D) (ha : ∀ u ∈ D, ∀ p ∈ l, Apart u p) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ z ∈ remove D x y,
      Tendsto (fun r : ℝ => r ^ (2*Δ) * contact (fun v => E (l ++ v)) x z y r)
        (𝓝[>] 0) (𝓝 (τ * C (fun v => E (l ++ v)) 0 x y [])) := by
  intro x hx y hy hxy z hz
  have h := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ
    fun j _ => contact_branch he hb hn hl hw ha hx hy hxy hz i j
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  simp only [contact,C,op_zero,Finset.mul_sum]
  exact h.congr fun r => Finset.sum_comm

end StressTensor.Cone
end
