module

public import StressTensor.Separation.Sum

/-! Lift the elementary local statements for ordinary magnetic spectators
to the full class of orbit sums needed by the induction. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open QFTInfra.Foundation

def Elementary (Δ τ : ℝ) (s : ℕ → Finset ℝ) (E : MatrixElement) (D : Set (Point 2)) :=
  ∀ (l : List (Point 2)), 0 ∉ l → l.Nodup → (∀ u ∈ l, ∃ z ∈ D, ∃ g, act g z = u) → ∀ U ⊆ D,
    (∀ z ∈ U, ∀ p ∈ l, Apart z p) → Rule Δ τ s (fun v => E (l ++ v)) U

variable {Δ τ : ℝ} {s : ℕ → Finset ℝ} {E F : MatrixElement} {D U : Set (Point 2)}
    {x y z : Point 2} {a : Fin 4}

theorem act_origin (g : Fin 4) : act g 0 = 0 := by
  ext i
  simp [act]

theorem Chamber.act_ne_zero (hx : Chamber x) (g : Fin 4) : act g x ≠ 0 := by
  rw [← act_origin g]
  exact (act_injective g).ne hx.ne_zero

theorem Apart.image (h : Apart x y) (g : Fin 4) : Apart x (act g y) :=
  fun j k => by rw [← act_op]; exact h j _

theorem Apart.left (h : Apart x y) (g : Fin 4) : act g x ≠ y := by
  simpa only [act_zero] using h g 0

theorem Chamber.image_ne (hx : Chamber x) (hy : Chamber y) (ha : a ≠ 0 ∨ x ≠ y)
    (g : Fin 4) : act g x ≠ act (op g a) y := by
  by_cases he : x = y
  · subst y
    intro h
    have hi := hx.orbit h
    have hne := ha.resolve_right (not_not.mpr rfl)
    exact hne ((shift g).injective (by rw [shift_apply,shift_apply,zero_op,op_comm,← hi]))
  exact hx.apart hy he _ _

theorem Elementary.insert (h : Elementary Δ τ s E D) (hw : Window D)
    (hx : x ∈ D) (hy : y ∈ D) (ha : a ≠ 0 ∨ x ≠ y) :
    Elementary Δ τ s (C E a x y) (remove D x y) := by
  intro l hn hl horbit V hV hv
  let p := fun g => act g x :: act (op g a) y :: l
  have hh (g : Fin 4) : Rule Δ τ s (fun v => E (p g ++ v)) V := by
    have hx' := hw _ hx
    have hy' := hw _ hy
    refine h (p g) ?_ ?_ ?_ _ (fun _ hv => (hV hv).1) ?_
    · simp only [p,List.mem_cons,not_or]
      exact ⟨(hx'.act_ne_zero _).symm,(hy'.act_ne_zero _).symm,hn⟩
    · simp only [p,List.nodup_cons,List.mem_cons,not_or]
      refine ⟨⟨hx'.image_ne hy' ha g,?_⟩,?_,hl⟩
      · intro hm
        obtain ⟨z,hz,k,hk⟩ := horbit _ hm
        exact (hw _ hz.1).apart hx' hz.2.1 k g hk
      · intro hm
        obtain ⟨z,hz,k,hk⟩ := horbit _ hm
        exact (hw _ hz.1).apart hy' hz.2.2 k _ hk
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨x,hx,g,rfl⟩
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ⟨y,hy,op g a,rfl⟩
      obtain ⟨z,hz,h⟩ := horbit _ hu
      exact ⟨z,hz.1,h⟩
    · intro z hz u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ((hw _ (hV hz).1).apart hx' (hV hz).2.1).image _
      rcases List.mem_cons.mp hu with rfl|hu
      · exact ((hw _ (hV hz).1).apart hy' (hV hz).2.2).image _
      exact hv _ hz _ hu
  exact Rule.sum hh

theorem Elementary.stable (h : Elementary Δ τ s E D) (hw : Window D) :
    Stable Δ τ s E D := by
  intro F U hp
  have he : Window U ∧ Elementary Δ τ s F U := by
    induction hp with
    | nil => exact ⟨hw,h⟩
    | insert _ hx hy ha ih =>
      exact ⟨ih.1.remove _ _,Elementary.insert ih.2 ih.1 hx hy ha⟩
  exact he.2 [] (by simp) (by simp) (by simp) U (Set.Subset.refl _) (by simp)

end StressTensor.Separation
end
