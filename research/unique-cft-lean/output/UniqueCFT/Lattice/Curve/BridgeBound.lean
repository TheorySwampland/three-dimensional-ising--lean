module

public import UniqueCFT.Lattice.Curve.Decomposition
public import UniqueCFT.Lattice.Curve.GateSample
public import UniqueCFT.Lattice.Curve.Arm
public import UniqueCFT.Entropy.Curve.GateFinite
public import UniqueCFT.Entropy.Curve.Control
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A coarse lattice estimate with a common classical prior. Only
the terminal circular contacts need an infinite-plane limit. Each
reversal is exact in every pure finite box and the same observation
frame is used throughout the tree. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Metric MeasureTheory Inner.Polygon.Rectangle QFTModel.Ising3D Gate

variable {N w C C' : ℝ} {P B U V D : Set ℂ} {allowed : ℝ → Prop}

theorem Gate.boxSample_turn (hN : 0 < N)
    (hl : Disjoint U B) (hr : Disjoint V B) (hg : Disjoint U V)
    (hd : D ⊆ (U ∪ B ∪ V)ᶜ) (hs : Narrow.CurveCover ((U ∪ B ∪ V)ᶜ \ D)) :
    ∀ᵐ ω ∂law, ∀ n, boxSample N ∅ B U V ω n = boxSample N ∅ D U V ω n := by
  filter_upwards [avoid_null hN hs.volume_zero] with ω hw
  intro n
  let X := planeBox n
  let p := coord N ω
  have he : clip X p D = clip X p (U ∪ B ∪ V)ᶜ := by
    refine Finset.Subset.antisymm (mono X p hd) ?_
    intro i hi
    obtain ⟨hi,h⟩ := (mem_clip X p).mp hi
    exact (mem_clip X p).mpr ⟨hi,by_contra fun hc => hw i ⟨h,hc⟩⟩
  have hd' : Disjoint (U ∪ B ∪ V) D :=
    Set.disjoint_left.mpr fun _ hi hj => hd hj hi
  obtain ⟨h',h₃⟩ := Set.disjoint_union_left.mp hd'
  obtain ⟨h₁,h₂⟩ := Set.disjoint_union_left.mp h'
  rw [boxSample_empty,boxSample_empty]
  refine (Pinned.profile_pure _ X ∅).cmi_dual
    (disjoint X p hl) (disjoint X p hg) (disjoint X p h₁)
    (disjoint X p hr.symm) (disjoint X p h₂) (disjoint X p h₃) ?_
  rw [← clip_union,← clip_union,he,clip_compl,Finset.sdiff_empty]
  exact Finset.union_sdiff_of_subset (sub _ _ _)

private theorem terminal_control (ν : CriticalState) (hN : 0 < N) (θ : Circle) (d : ℂ)
    {r : ℝ} (hr : 0 < r)
    (ha : contact (planeEntropy ν) (N*r) (N*(3*r)) (N*(3*r)) ≤ C')
    (hb : B = frame θ d ⁻¹' ball 0 r)
    (hu : U ⊆ frame θ d ⁻¹' leftArm r (3*r))
    (hv : V ⊆ frame θ d ⁻¹' rightArm r (3*r)) :
    Control (boxSample N ∅ B U V) (1*C') := by
  rw [one_mul]
  subst B
  let A := frame θ d ⁻¹' ball 0 r
  let L := frame θ d ⁻¹' leftArm r (3*r)
  let R := frame θ d ⁻¹' rightArm r (3*r)
  have hi := Windows.arm r (by positivity : 0 ≤ 3*r) (by positivity : 0 ≤ 3*r)
  have hw := hi.frame θ d
  have ht := sample_eq (planeEntropy ν) hN hw.base_window hw.left_window hw.right_window
  refine ⟨sample (planeEntropy ν) N A L R,ht.1,?_,.of_forall fun ω => ?_⟩
  · refine le_trans (le_of_eq ht.2) ?_
    rw [reading_frame (planeEntropy_translation ν) hN θ d
      hi.base_window hi.left_window hi.right_window,reading_arm _ hN]
    exact ha
  refine ⟨boxSample N ∅ A L R ω,boxSample_limit_empty ν hN
    hw.base_window hw.left_window hw.right_window ω,fun n => ?_⟩
  rw [boxSample_empty,boxSample_empty]
  exact ((Pinned.law _ _).submodular _ (Finset.empty_subset _)).cmi_mono
    (mono _ _ hu) (mono _ _ hv) (disjoint _ _ hw.gap)

private theorem split_control {g : Gate}
    (hc : C ≤ C') (hN : 0 < N)
    (hf : ∀ ω : Circle × ℂ, g.Avoids (coord N ω) → ∀ n, g.Fees (planeBox n)
      (Pinned.profile (planeBoxLaw n) (planeBox n)) (coord N ω)
      (C * (1+(g.R + 2000*g.δ)/g.δ)^2))
    (k : g.Cuts P) (h : g.Opens P B U V) (hs : Narrow.CurveCover g.seam)
    (child : ∀ i < g.count,
      Control (boxSample N ∅ (g.base i) (g.piece false i) (g.piece true i)) (w*C')) :
    Control (boxSample N P B U V) (g.price w * C') := by
  let A := (1+(g.R + 2000*g.δ)/g.δ)^2
  have ht := Control.sum (J := Finset.range g.count)
    (H := fun i => boxSample N ∅ (g.base i) (g.piece false i) (g.piece true i))
    (fun i hi => child i (Finset.mem_range.mp hi))
  refine ((Control.const ((14+(g.count:ℝ))*(C*A))).add ht).weaken ?_ |>.mono ?_
  · rw [Finset.card_range]
    have hp : 0 ≤ (14+(g.count:ℝ))*A := by unfold A; positivity
    calc
      _ = (14+(g.count:ℝ))*A*C + g.count*(w*C') := by ring
      _ ≤ (14+(g.count:ℝ))*A*C' + g.count*(w*C') :=
        add_le_add (mul_le_mul_of_nonneg_left hc hp) le_rfl
      _ = g.price w*C' := by unfold price A; ring
  filter_upwards [avoid_null hN hs.volume_zero] with ω hw
  intro n
  simp only [boxSample_empty]
  exact h.finite k (Pinned.law _ _) (hf ω hw n) hw

theorem exists_bridge_control (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {allowed : ℝ → Prop} {N w C' : ℝ} {P B U V : Set ℂ}, 0 < N →
      (∀ r : ℝ, 0 < r → allowed r → contact (planeEntropy ν) (N*r) (N*(3*r)) (N*(3*r)) ≤ C') →
      C ≤ C' → Bridge allowed w P B U V → Control (boxSample N P B U V) (w*C') := by
  obtain ⟨C,hC,hf⟩ := exists_fee ν
  refine ⟨C,hC,?_⟩
  intro allowed N w C' P B U V hN ha hc h
  induction h with
  | terminal θ d hr ht hb hu hv => exact terminal_control ν hN θ d hr (ha _ hr ht) hb hu hv
  | swap _ ih =>
    apply ih.mono
    exact .of_forall fun ω n => le_of_eq (cmi_symm _ _ _ _)
  | turn hl hr hg hd hs _ ih =>
    exact ih.mono ((boxSample_turn hN hl hr hg hd hs).mono fun _ h n => (h n).le)
  | split g k h hs _ ih => exact split_control hc hN (hf g hN) k h hs ih
  | weaken _ hw ih => exact ih.weaken (mul_le_mul_of_nonneg_right hw (hC.le.trans hc))

theorem exists_bridge_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {allowed : ℝ → Prop} {N w C' : ℝ} {P B U V : Set ℂ}, 0 < N →
      (∀ r : ℝ, 0 < r → allowed r → contact (planeEntropy ν) (N*r) (N*(3*r)) (N*(3*r)) ≤ C') →
      C ≤ C' → Bridge allowed w P B U V → Window P → Window B → Window U → Window V →
      pinReading (Pinned.regionProfile (planeLaw ν)) N P B U V ≤ w*C' := by
  obtain ⟨C,hC,h⟩ := exists_bridge_control ν
  refine ⟨C,hC,?_⟩
  intro allowed N w C' P B U V hN ha hc ht hp hb hu hv
  exact (h hN ha hc ht).limit (pinSample_integrable _ hN hp hb hu hv)
    (boxSample_limit ν hN hp hb hu hv)

theorem exists_bridge_reading (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {allowed : ℝ → Prop} {N w C' : ℝ} {B U V : Set ℂ}, 0 < N →
      (∀ r : ℝ, 0 < r → allowed r → contact (planeEntropy ν) (N*r) (N*(3*r)) (N*(3*r)) ≤ C') →
      C ≤ C' → Bridge allowed w ∅ B U V → Window B → Window U → Window V →
      reading (planeEntropy ν) N B U V ≤ w*C' := by
  obtain ⟨C,hC,h⟩ := exists_bridge_control ν
  refine ⟨C,hC,?_⟩
  intro allowed N w C' B U V hN ha hc ht hb hu hv
  have hi := sample_eq (planeEntropy ν) hN hb hu hv
  rw [← hi.2]
  exact (h hN ha hc ht).limit hi.1 (boxSample_limit_empty ν hN hb hu hv)

end UniqueCFT.Entropy.Sweep.Curve
end
