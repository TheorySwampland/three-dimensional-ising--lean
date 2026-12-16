module

public import UniqueCFT.Lattice.Report.Null.Order.Growth
public import UniqueCFT.Lattice.Report.Null.Order.Layer

/-! The deformed estimate follows by induction on the augmentation
filtration. Split the outer expectation at the inner root radius.
In the leading part one spare real power absorbs all growth of
the inner reading. The remaining entries only see lower layers. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open QFTModel.Ising3D Radial Resampling
open scoped Classical TensorProduct

variable {A Y : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {S : ℕ → Set (Bundle A Y)}
    {P : ℕ → Module.End A (Bundle A Y)} {U : ℕ → Module.End ℝ ↥(localized Y)}

def Improves (B : Base A) (S : ℕ → Set (Bundle A Y))
    (U : ℕ → Module.End ℝ ↥(localized Y)) : Prop :=
  ∀ d p : ℕ, ∃ D K : ℕ, ∃ C : ℝ, ∃ T : Module.End A (Bundle A Y),
    0 ≤ C ∧ B.Small 1 (T - LinearMap.id) ∧ MatrixControl (fun _ => T) ∧
    ∀ x ∈ S D, ∀ l : A →ₗ[ℝ] ℝ, ∀ j,
      cost j ^ d * gauge p (U j (coefficient l (T x))) ≤ C * gauge K (coefficient l (T x))

omit [FiniteDimensional ℝ A] in
private theorem remainder_small (hp : ∀ j, B.Small 1 (P j - (U j).baseChange A))
    {T : Module.End A (Bundle A Y)} (ht : B.Small 1 (T-LinearMap.id)) (j : ℕ) :
    B.Small 1 (P j - ((U j).baseChange A).comp T) := by
  intro x
  have h := (B.layer _ 1).sub_mem (hp j x) (B.push ((U j).baseChange A) (ht x))
  rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.id_apply,map_sub,
    sub_sub_sub_cancel_right] at h
  exact h

theorem layered (ha : Antitone S) (hs : ∀ D x, x ∈ S D → ∀ m, P m x ∈ S D)
    (hn : Rapid.Nested P) (hg : MatrixControl P) (hu : Control U)
    (hp : ∀ j, B.Small 1 (P j - (U j).baseChange A))
    (hi : Improves B S U) (k : ℕ) : Layer B S P k := by
  induction k with
  | zero => exact initial B S P
  | succ k ih =>
    intro l hl d p
    obtain ⟨D,K,C,T,hC,ht,hT,he⟩ := hi (d+1) p
    let R := fun j => P j - ((U j).baseChange A).comp T
    have hr : ∀ j, B.Small 1 (R j) := remainder_small hp ht
    have hR : MatrixControl R := hg.sub ((MatrixControl.lift A hu).comp hT)
    obtain ⟨L,hL⟩ := ((hT.comp hg).grows l) K
    obtain ⟨D',he'⟩ := ih.error ha hr hR L hl d p
    refine ⟨max D D',fun x hx => ?_⟩
    have hx' := ha (le_max_left D D') hx
    obtain ⟨M,hM,hm⟩ := hL x
    let f := fun j => coefficient l (T (P (inner L j) x))
    have hb : Bound d p (fun j => U j (f j)) := by
      refine ⟨C*M,mul_nonneg hC hM,fun j => ?_⟩
      exact pay_inner L j d hC hM (hm (inner L j)) (he _ (hs D x hx' _) l j)
    have hh := (he' x (ha (le_max_right D D') hx)).add hb
    have ht' (j : ℕ) : coefficient l (R j (P (inner L j) x)) + U j (f j) =
        coefficient l (P j x) := by
      simp only [R,f,LinearMap.sub_apply,LinearMap.comp_apply,map_sub,
        coefficient_baseChange,hn _ _ (inner_le L j),sub_add_cancel]
    simp_rw [ht'] at hh
    exact hh

variable [Fintype Y]

theorem truncate (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (hc : Compatible w a q)
    (ha : Antitone S)
    (hs : ∀ D x, x ∈ S D → ∀ m, project B w a q m x ∈ S D)
    (hi : Improves B S (base w a (realPart B q))) (d p : ℕ) :
    ∃ D : ℕ, ∀ x ∈ S D, ∀ l : A →ₗ[ℝ] ℝ,
      Bound d p (fun j => coefficient l (project B w a q j x)) := by
  have hp (j : ℕ) : B.Small 1
      (project B w a q j - (base w a (realPart B q) j).baseChange A) := by
    have hh := project_small B w a q j
    rw [base_eq] at hh
    exact hh
  exact (layered ha hs (project_nested B w a q hc) (MatrixControl.actual B w a q)
    (Control.real _ _ _) hp hi B.order).uniform ha d p

end UniqueCFT.Report.Null.Truncation
end
