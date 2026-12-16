module

public import UniqueCFT.Conformal.Pressure.Opening.Pair
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Vanishing added-opening error in a local rectangle

The boost sequence may depend on the remote profile. Only the fixed
reference rectangle enters the resulting upper bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Short Pulse PulseWord.Algebra Set Filter
open UniqueCFT.Modular.Inclusion
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {w M : ℝ} {g f : Profile}

namespace Opening

theorem vanishing_of_range (K : Kinematics G) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (ht : ThinRange G.vacuum (planeNet G.net))
    (hw : 0 < w) (hm : 0 < M) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (htop : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => chargeAt G.vacuum (G.net.cut 0)
      (join (G.net.cut 0) (cell G.net (hr n) (center w) M))
      (cell G.net (hr n) (wings w) M)) atTop (𝓝 0) := by
  let X n := cell G.net (hr n) (center w) M
  let Y n := cell G.net (hr n) (wings w) M
  have h₀ : center w ⊆ Icc (-w) w := fun _ h => Ioo_subset_Icc_self (abs_lt.mp h)
  have h₁ : wings w ⊆ flanks (-w) w w := by
    intro x hx
    change 2*w < |x| at hx
    rcases lt_abs.mp hx with h | h
    · exact Or.inr (show w+w ≤ x by linarith only [h])
    · exact Or.inl (show x ≤ -w-w by linarith only [h])
  let d : SeparatedTilt G.net atTop
      (fun n => (mirror G.base).image (X n)) (fun n => (mirror G.base).image (Y n)) :=
    ⟨-w,w,w,M,r,neg_le_self hw.le,hw,hm,hr,htop,
      Eventually.of_forall fun i => mirror_cell K (hr i) (center_open w) h₀ M,
      Eventually.of_forall fun i => mirror_cell K (hr i) (wings_open w) h₁ M⟩
  exact d.tendsto_reflected_of_range K v hl ht

theorem vanishing (K : Kinematics G) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (ht : ThinControl G.vacuum (planeNet G.net))
    (hw : 0 < w) (hm : 0 < M) {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (htop : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => chargeAt G.vacuum (G.net.cut 0)
      (join (G.net.cut 0) (cell G.net (hr n) (center w) M))
      (cell G.net (hr n) (wings w) M)) atTop (𝓝 0) :=
  vanishing_of_range K v hl ht.range hw hm hr htop

end Opening

namespace Budget

theorem added_of_range [TopologicalSpace.SeparableSpace H]
    (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (ht : ThinRange G.vacuum (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hp : Propagates G.net)
    (hg : Remote w g) (hf : Small w f)
    {Q P : VonNeumannAlgebra H}
    (h₀ : join Q (G.net.alg (rest w)) = G.net.cut 0)
    (h₁ : join P (G.net.alg (rest w)) = G.net.cut f) :
    let Y := G.net.alg (rest w)
    let large := G.net.alg (region g ∩ develop (closure (opening w))ᶜ)
    ∃ (left right : ℕ → VonNeumannAlgebra H) (reflected : VonNeumannAlgebra H),
      (∀ᶠ n in atTop, AddedPair G.vacuum P Q large Y (left n) (right n) reflected) ∧
      Tendsto (fun n => chargeAt G.vacuum (join Q Y)
        (join (join Q Y) (left n)) (right n)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hg.toRegular.bounded
  let M := max A w + 1
  have hm : w < M := (le_max_right _ _).trans_lt (lt_add_one _)
  have hb (x : ℝ) : -M < g x := by
    have he : A < M := (le_max_left _ _).trans_lt (lt_add_one _)
    exact (neg_lt_neg he).trans_le (abs_le.mp (hA x)).1
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  have he : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm' : Tendsto (fun n => r n*M) atTop (𝓝 0) := by simpa using he.mul_const M
  refine ⟨fun n => Opening.cell G.net (hr n) (Opening.center w) M,
    fun n => Opening.cell G.net (hr n) (Opening.wings w) M,G.net.cut (-f),?_,?_⟩
  · filter_upwards [he.eventually_lt_const one_pos,
      hm'.eventually_lt_const (div_pos hg.pos (by norm_num : (0:ℝ)<4))] with n hn hn'
    exact Opening.pair K D v hl hh hp hg hf h₀ h₁ (hr n) hn.le hm hn'.le hb
  · rw [h₀]
    exact Opening.vanishing_of_range K v hl ht hg.pos (hg.pos.trans hm) hr he

theorem added [TopologicalSpace.SeparableSpace H]
    (K : Kinematics G) (D : CutData K.system) (v : Vacuum G.vacuum)
    (hl : Sweep.PlanarLocal (planeNet G.net)) (ht : ThinControl G.vacuum (planeNet G.net))
    (hh : HorizontalRemoval G.net) (hp : Propagates G.net)
    (hg : Remote w g) (hf : Small w f)
    {Q P : VonNeumannAlgebra H}
    (h₀ : join Q (G.net.alg (rest w)) = G.net.cut 0)
    (h₁ : join P (G.net.alg (rest w)) = G.net.cut f) :
    let Y := G.net.alg (rest w)
    let large := G.net.alg (region g ∩ develop (closure (opening w))ᶜ)
    ∃ (left right : ℕ → VonNeumannAlgebra H) (reflected : VonNeumannAlgebra H),
      (∀ᶠ n in atTop, AddedPair G.vacuum P Q large Y (left n) (right n) reflected) ∧
      Tendsto (fun n => chargeAt G.vacuum (join Q Y)
        (join (join Q Y) (left n)) (right n)) atTop (𝓝 0) :=
  added_of_range K D v hl ht.range hh hp hg hf h₀ h₁

end Budget
end UniqueCFT.Entropy.Pressure
end
