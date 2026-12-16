module

public import UniqueCFT.Geometry.Wedge.Reposition
public import UniqueCFT.Entropy.Pulse.NotchTube
public import UniqueCFT.Entropy.Contact.Seam
import Mathlib.Tactic.Linarith

/-! The lower opening removed from a half-plane and its slightly expanded
upper complement. Only the latter enters the bounded-region duality test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {f : Profile} {O E : Set ℂ} {e : ℝ}

def upper (f : Profile) (e : ℝ) : Set ℂ := {z | f z.re - e < z.im}
def lower (f : Profile) : Set ℂ := {z | z.im < f z.re}
def opening (f : Profile) : Set ℂ := above 0 ∩ lower f

def core (O : Set ℂ) (f : Profile) : Set ℂ := closure O ∩ {z | f z.re ≤ z.im}

theorem upper_open (hf : Roof f) (e : ℝ) : IsOpen (upper f e) :=
  isOpen_lt ((hf.continuous.comp Complex.continuous_re).sub continuous_const)
    Complex.continuous_im

theorem lower_open (hf : Roof f) : IsOpen (lower f) :=
  isOpen_lt Complex.continuous_im (hf.continuous.comp Complex.continuous_re)

theorem opening_open (hf : Roof f) : IsOpen (opening f) :=
  (open_above 0).inter (lower_open hf)

theorem upper_half (hf : Roof f) : upper f 0 ⊆ above 0 := by
  intro z hz
  exact (hf.nonneg _).trans_lt (by simpa only [upper,sub_zero,mem_ofPred_eq] using hz)

theorem upper_mono (f : Profile) (he : 0 ≤ e) : upper f 0 ⊆ upper f e :=
  fun _ hz => (sub_le_sub_left he _).trans_lt hz

theorem lower_half (hf : Roof f) : below 0 ⊆ lower f :=
  fun _ hz => lt_of_lt_of_le hz (hf.nonneg _)

theorem disjoint_opening (f : Profile) : Disjoint (upper f 0) (opening f) := by
  rw [Set.disjoint_left]
  intro z hz hx
  exact hx.2.not_ge (by simpa only [sub_zero] using
    (show f z.re - 0 < z.im from hz).le)

theorem core_closed (hf : Roof f) (O : Set ℂ) : IsClosed (core O f) :=
  isClosed_closure.inter (isClosed_le (hf.continuous.comp Complex.continuous_re)
    Complex.continuous_im)

theorem core_upper (he : 0 < e) (O : Set ℂ) (f : Profile) :
    core O f ⊆ upper f e :=
  fun _ hz => (sub_lt_self _ he).trans_le hz.2

theorem cover_core (ho : O ⊆ above 0) (f : Profile) :
    ∀ z ∈ (closure (core O f))ᶜ, z.im ≠ 0 → z ∈ (closure O)ᶜ ∪ opening f := by
  intro z hz h
  by_cases hm : z ∈ closure O
  · have hi : 0 ≤ z.im := closure_minimal
      (s := O) (t := {w : ℂ | 0 ≤ w.im}) (fun w hw => (show 0 < w.im from ho hw).le)
      (isClosed_le continuous_const Complex.continuous_im) hm
    have hl : z.im < f z.re := lt_of_not_ge fun he => hz (subset_closure ⟨hm,he⟩)
    exact .inr ⟨hi.lt_of_ne h.symm,hl⟩
  · exact .inl hm

theorem cap_bounded (a L : ℝ) : Bornology.IsBounded (capWindow a L) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨|L|+a+a,fun z hz => ?_⟩
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hz
  have ha := h₀.trans h₁
  have hw : capWidth a z.im ≤ a := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨ha.le,by nlinarith [sq_nonneg (z.im-a)]⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · exact abs_le.mpr ⟨by linarith [abs_nonneg L], by linarith [le_abs_self L]⟩
  · rw [abs_of_pos h₀]
    exact h₁.le

end UniqueCFT.Entropy.Notch
end
