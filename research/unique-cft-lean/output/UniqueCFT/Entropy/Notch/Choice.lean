module

public import UniqueCFT.Entropy.Notch.Shape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Selection of one physical window for every transverse support
size. No exceptional set of dilation parameters is needed here. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {f : Profile} {O E : Set ℂ} {e : ℝ}

/-- A weaker form of the isolated straight tube estimate. -/
def Windows (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ a L E e, 0 < e ∧
    {z : ℂ | |z.re-L/2| < R ∧ 0 < z.im ∧ z.im < e} ⊆ E ∧ E ⊆ capWindow a L ∧
    chargeAt Ω (M (above 0)).commutant (M (capWindow a L)).commutant (M E) ≠ ⊤

theorem windows_of_isolated (h : Pulse.IsolatedCost Ω M) : Windows Ω M :=
  fun _ hr => h.exists_window hr

structure Choice (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (f : Profile) (O : Set ℂ) : Prop where
  open_set : IsOpen O
  bounded : Bornology.IsBounded O
  half : O ⊆ above 0
  inside : opening f ⊆ O
  reserve : (O ∩ upper f 0).Nonempty
  finite : chargeAt Ω (M (above 0)).commutant (M O).commutant (M (opening f)) ≠ ⊤

theorem Windows.choose (hw : Windows Ω M) (hm : Monotone M)
    (hf : Roof f) {d : ℝ} (hd : 0 < d) :
    ∃ r c O, 0 < r ∧ 1/r^2 ≤ d ∧ Choice Ω M (shallow r c f) O := by
  obtain ⟨R,hr,hR⟩ := hf.compact
  obtain ⟨B,hb,hB⟩ := hf.height
  obtain ⟨a,L,E,e,he,hi,ho,hc⟩ := hw R hr
  let r := 1 + (2*B/e + 1/d)
  have hh : 1 < r := by unfold r; exact lt_add_of_pos_right _ (by positivity)
  have hp : 0 < r := zero_lt_one.trans hh
  have ht : 1/r^2 ≤ d := by
    have h₁ : 1/d ≤ r := by unfold r; linarith [show 0 ≤ 2*B/e by positivity]
    have h₂ : 1/d ≤ r^2 := h₁.trans (by nlinarith)
    exact (div_le_iff₀ (by positivity : 0 < r^2)).mpr
      (by simpa only [mul_comm] using (div_le_iff₀ hd).mp h₂)
  have hf' (x : ℝ) : shallow r (L/2) f x < e/2 := by
    have h₁ : 2*B/e < r := by unfold r; linarith [show 0 < 1/d by positivity]
    have h₂ := (div_lt_iff₀ he).mp h₁
    exact (div_lt_iff₀ hp).mpr (by linarith only [h₂,hB (x-L/2)])
  have hx : opening (shallow r (L/2) f) ⊆ E := by
    rintro z ⟨hu,hv⟩
    have hh' : z.im < shallow r (L/2) f z.re := hv
    refine hi ⟨lt_of_not_ge fun h => ?_,hu,hh'.trans ((hf' _).trans (half_lt_self he))⟩
    rw [shallow,hR _ h,zero_div] at hh'
    exact hh'.not_ge (show 0 < z.im from hu).le
  refine ⟨r,L/2,capWindow a L,hp,ht,open_capWindow _ _,cap_bounded _ _,
    fun _ hz => hz.1,hx.trans ho,?_,ne_top_of_le_ne_top hc (chargeAt_mono _ _ _ (hm hx))⟩
  refine ⟨⟨L/2,e/2⟩,ho (hi ⟨?_,half_pos he,half_lt_self he⟩),?_⟩
  · change |L/2-L/2| < R
    rwa [sub_self,abs_zero]
  · change shallow r (L/2) f (L/2) - 0 < e/2
    rw [sub_zero]
    exact hf' _

end UniqueCFT.Entropy.Notch
end
