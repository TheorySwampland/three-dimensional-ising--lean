module

public import UniqueCFT.Lattice.Loop.ContactQuarter
public import UniqueCFT.Entropy.Curve.Dual
public import UniqueCFT.Conformal.Modular.Table.Jump

/-!
At unit orbit radius the net can jump at only countably many widths.
Use the same dilation on all larger widths to recover the right
intersection at every physical orbit radius outside that exception.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Bornology UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Table

structure Resize (F : ℝ → ℝ → Set ℂ) : Prop where
  interior : ∀ d r, IsOpen (F d r)
  bound : ∀ d r, IsBounded (F d r)
  strict : ∀ d, ∀ {r s : ℝ}, r < s → closure (F d r) ⊆ F d s
  scale : ∀ d : ℝ, 0 < d → ∀ q : ℝ, magnify d (F 1 q) = F d (d*q)

namespace Resize

variable {F G : ℝ → ℝ → Set ℂ}

theorem arc {a b : ℝ} (hab : a ≤ b) : Resize (fun d r => region d r a b) :=
  ⟨fun _ _ => region_open _ _ _ _,fun _ _ => (window _ _ _ _).bounded,
    fun _ _ _ ht => radius_enlarge hab ht,fun _ hd q => by
      simpa only [mul_one] using magnify_region hd 1 q a b⟩

theorem inter (h : Resize F) (g : Resize G) : Resize (fun d r => F d r ∩ G d r) := by
  refine ⟨fun _ _ => (h.interior _ _).inter (g.interior _ _),
    fun _ _ => (h.bound _ _).subset inter_subset_left,?_,?_⟩
  · intro d r s ht
    exact subset_inter ((closure_mono inter_subset_left).trans (h.strict _ ht))
      ((closure_mono inter_subset_right).trans (g.strict _ ht))
  intro d hd q
  simp only [← h.scale d hd q,← g.scale d hd q,magnify,
    image_inter (smul_right_injective ℂ hd.ne')]

theorem union (h : Resize F) (g : Resize G) : Resize (fun d r => F d r ∪ G d r) := by
  refine ⟨fun _ _ => (h.interior _ _).union (g.interior _ _),
    fun _ _ => (h.bound _ _).union (g.bound _ _),?_,?_⟩
  · intro d r s ht
    rw [closure_union]
    exact union_subset_union (h.strict _ ht) (g.strict _ ht)
  intro d hd q
  simp only [← h.scale d hd q,← g.scale d hd q,magnify,image_union]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {d q : ℝ}

def jumps (M : Set ℂ → VonNeumannAlgebra H) (F : ℝ → ℝ → Set ℂ) :=
  {q | ¬ RightRegular (M ∘ F 1) q}

theorem exceptional [TopologicalSpace.SeparableSpace H] (h : Resize F) (hm : Monotone M) :
    (jumps M F).Countable := by
  apply countable_jump
  intro r s hrs
  rcases hrs.eq_or_lt with hr|hr
  · exact hr ▸ le_rfl
  exact hm (subset_closure.trans (h.strict 1 hr))

theorem exact (h : Resize F)
    (hb : ∀ ⦃A B⦄, IsBounded B → IsOpen A → A.Nonempty → closure B ⊆ A →
      (M (closure B)ᶜ).commutant ≤ M A)
    (hd : 0 < d) (hs : PlanarMap Ω M M (fun z => d • z))
    (hn : (F d (d*q)).Nonempty) (hq : q ∉ jumps M F) :
    Curve.Exact M (F d (d*q)) := by
  obtain ⟨u,_,hu⟩ := hs
  have he (t : ℝ) : M (F 1 t) = conjugate u (M (F d (d*t))) := by
    rw [← hu _ (h.interior _ _) (h.bound _ _),← h.scale d hd t,magnify,
      preimage_image_eq _ (smul_right_injective ℂ hd.ne')]
  have hr : RightRegular (M ∘ F 1) q := by_contra hq
  have hi : conjugate u (M (closure (F d (d*q)))ᶜ).commutant ≤ M (F 1 q) := by
    apply hr.2
    rintro _ ⟨t,ht,rfl⟩
    rw [Function.comp_apply,he]
    have hi := h.strict d (mul_lt_mul_of_pos_left ht hd)
    exact conjugate_mono _ (hb (h.bound _ _) (h.interior _ _)
      (hn.mono (subset_closure.trans hi)) hi)
  rw [he] at hi
  simpa only [conjugate_inv] using! conjugate_mono u⁻¹ hi

end Resize
end UniqueCFT.Entropy.Sweep.ArcLoop
end
