module
public import StressTensor.Route.Orbit

/-! Positivity of the chamber polynomial cone, also after multiplying by
a nonnegative function of all squared channel amplitudes. Each word is
either nonnegative pointwise or odd under a permutation preserving every
amplitude. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

variable {f : Fold} {R : ℕ} {x y : Site}

theorem local_value (σ : BoxConfig R) (hx : x ∈ box R) :
    localSpin .free σ x = 1 ∨ localSpin .free σ x = -1 := by
  cases h : σ ⟨x,hx⟩ <;> simp [localSpin, hx, h]

def orient (hx : Valid f R x) (p q r : Bool) : Action f R :=
  ((if p then negate hx else Action.refl f R).trans
      (if q then swapS hx else Action.refl f R)).trans
    (if r then swapT hx else Action.refl f R)

def orientSign (p q r : Bool) (c : Color) : ℝ :=
  (if r then signT c else 1) * (if q then signS c else 1) * (if p then -1 else 1)

theorem Y_orient (hx : Valid f R x) (p q r : Bool) (σ : BoxConfig R) (c : Color) :
    Y f R x c ((orient hx p q r).perm σ) = orientSign p q r c * Y f R x c σ := by
  have h₀ (τ : BoxConfig R) : Y f R x c ((negate hx).perm τ) = -Y f R x c τ :=
    Y_flip hx τ c
  have h₁ (τ : BoxConfig R) : Y f R x c ((swapS hx).perm τ) = signS c * Y f R x c τ :=
    Y_s hx τ c
  have h₂ (τ : BoxConfig R) : Y f R x c ((swapT hx).perm τ) = signT c * Y f R x c τ :=
    Y_t hx τ c
  cases p <;> cases q <;> cases r <;>
    simp [orient, orientSign, Action.trans, Action.refl, h₀, h₁, h₂, mul_assoc]

theorem Y_orient_other (hx : Valid f R x) (hy : Valid f R y) (hne : y ≠ x)
    (p q r : Bool) (σ : BoxConfig R) (c : Color) :
    Y f R y c ((orient hx p q r).perm σ) = Y f R y c σ := by
  have h₀ (τ : BoxConfig R) : Y f R y c ((negate hx).perm τ) = Y f R y c τ :=
    Y_flip_other hx hy hne (Finset.Subset.refl _) τ c
  have h₁ (τ : BoxConfig R) : Y f R y c ((swapS hx).perm τ) = Y f R y c τ :=
    Y_relabel_other hx hy hne f.box_s τ c
  have h₂ (τ : BoxConfig R) : Y f R y c ((swapT hx).perm τ) = Y f R y c τ :=
    Y_relabel_other hx hy hne f.box_t τ c
  cases p <;> cases q <;> cases r <;>
    simp [orient, Action.trans, Action.refl, h₀, h₁, h₂]

set_option maxHeartbeats 1000000 in
private theorem nonnegative_channel {a b c d : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    ∃ p q r : Bool, ∀ i : Color, 0 ≤ orientSign p q r i * channel a b c d i := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num [Bool.exists_bool, Color, Fin.forall_fin_succ, orientSign, signS, signT, channel]

/-- Simultaneously put all the channels in the nonnegative orthant on a
specified finite set of representatives. -/
theorem orient_all (f : Fold) (σ : BoxConfig R) (S : Finset Site) :
    ∃ a : Action f R, ∀ x ∈ S, Valid f R x → ∀ i, 0 ≤ Y f R x i (a.perm σ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨Action.refl f R, by simp⟩
  | insert x S hx ih =>
    obtain ⟨a, ha⟩ := ih
    by_cases h : Valid f R x
    · obtain ⟨p,q,r,hpos⟩ := nonnegative_channel (local_value (a.perm σ) h.2)
        (local_value (a.perm σ) (f.box_s h.2)) (local_value (a.perm σ) (f.box_t h.2))
        (local_value (a.perm σ) (f.box_s (f.box_t h.2)))
      refine ⟨a.trans (orient h p q r), ?_⟩
      intro y hy hv i
      change 0 ≤ Y f R y i ((orient h p q r).perm (a.perm σ))
      by_cases he : y = x
      · subst y
        rw [Y_orient]
        exact hpos i
      rw [Y_orient_other h hv he]
      exact ha y ((Finset.mem_insert.mp hy).resolve_left he) hv i
    · refine ⟨a, fun y hy hv i => ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | h'
      · exact (h hv).elim
      exact ha y h' hv i

theorem monomial_dichotomy {w : Word} (hw : Allowed f R w) :
    (∀ σ, 0 ≤ monomial f R w σ) ∨
      ∃ a : Action f R, ∀ σ, monomial f R w (a.perm σ) = -monomial f R w σ := by
  by_cases h : ∀ σ, 0 ≤ monomial f R w σ
  · exact Or.inl h
  obtain ⟨σ,hσ⟩ := not_forall.mp h
  obtain ⟨a, ha⟩ := orient_all f σ (box R)
  have hp : 0 ≤ monomial f R w (a.perm σ) := by
    unfold monomial
    apply List.prod_nonneg
    intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact ha _ (hw _ hp).2 (hw _ hp) _
  rcases a.monomial_sign hw with h | h
  · exact (hσ ((h σ) ▸ hp)).elim
  exact Or.inr ⟨a,h⟩

variable {F G : BoxConfig R → ℝ}

theorem Good.nonneg (hF : Good f R F) (hG : ∀ σ, 0 ≤ G σ)
    (hi : ∀ σ τ, (∀ x : Site, Valid f R x → ∀ c : Color,
      Y f R x c σ ^ 2 = Y f R x c τ ^ 2) → G σ = G τ) : 0 ≤ ∑ σ, F σ * G σ := by
  obtain ⟨n,h⟩ := hF
  induction h with
  | word w hw _ =>
    rcases monomial_dichotomy hw with hp | ⟨a,ha⟩
    · exact Finset.sum_nonneg fun σ _ => mul_nonneg (hp σ) (hG σ)
    have hsum := Equiv.sum_comp a.perm (fun σ => monomial f R w σ * G σ)
    have hg (σ : BoxConfig R) : G (a.perm σ) = G σ := hi _ _ (a.sq_eq σ)
    simp only [ha, hg, neg_mul, Finset.sum_neg_distrib] at hsum
    linarith
  | add _ _ ih ig =>
    simp only [add_mul, Finset.sum_add_distrib]
    exact add_nonneg ih ig
  | smul ha _ ih =>
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_nonneg ha ih

theorem Good.sum_nonneg (hF : Good f R F) : 0 ≤ ∑ σ, F σ := by
  simpa only [mul_one] using hF.nonneg (G := fun _ => 1) (fun _ => zero_le_one)
    (fun _ _ _ => rfl)

end StressTensor.Route
end
