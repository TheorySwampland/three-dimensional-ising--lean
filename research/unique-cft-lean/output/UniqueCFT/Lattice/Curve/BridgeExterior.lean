module

public import UniqueCFT.Lattice.Curve.BridgeBound
public import UniqueCFT.Lattice.Inner.Saturation.Radius
import Mathlib.Tactic.Positivity

/-! Bounds on an unbounded exterior are asserted simultaneously for
all its bounded subwindows. Neither the price nor the mesh threshold
depends on the subwindow. A single finite bridge only probes finitely
many of the radii at which contact convergence is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Set Filter MeasureTheory Inner.Saturation Inner.Polygon.Rectangle Gate QFTModel.Ising3D
open scoped Topology

variable {N w : ℝ} {P B U V X Y : Set ℂ} {allowed : ℝ → Prop}

theorem Bridge.eventually {ι : Type*} {l : Filter ι} {f : ι → ℝ → Prop}
    (h : Bridge allowed w P B U V) (hf : ∀ r : ℝ, 0 < r → allowed r → ∀ᶠ i in l, f i r) :
    ∀ᶠ i in l, Bridge (f i) w P B U V := by
  induction h with
  | terminal θ d hr ht hb hu hv =>
    exact (hf _ hr ht).mono fun _ hi => .terminal θ d hr hi hb hu hv
  | swap _ ih => exact ih.mono fun _ hi => .swap hi
  | turn hl hr hg hd hs _ ih => exact ih.mono fun _ hi => .turn hl hr hg hd hs hi
  | split g k h hs _ ih =>
    have ht := (eventually_all_finset (Finset.range g.count)).mpr fun j hj =>
      ih j (Finset.mem_range.mp hj)
    exact ht.mono fun _ hi => .split g k h hs fun j hj => hi j (Finset.mem_range.mpr hj)
  | weaken _ hw ih => exact ih.mono fun _ hi => .weaken hi hw

theorem Gate.boxSample_mono (N : ℝ) (P B : Set ℂ) (hd : Disjoint U V)
    (hx : X ⊆ U) (hy : Y ⊆ V) (ω : Circle × ℂ) (n : ℕ) :
    boxSample N P B X Y ω n ≤ boxSample N P B U V ω n :=
  ((Pinned.law _ _).submodular _ (sub _ _ P)).cmi_mono
    (mono _ _ hx) (mono _ _ hy) (disjoint _ _ hd)

theorem exists_bridge_exterior (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ {allowed : ℝ → Prop} {N w C' : ℝ} {P B U V : Set ℂ}, 0 < N →
      (∀ r : ℝ, 0 < r → allowed r → contact (planeEntropy ν) (N*r) (N*(3*r)) (N*(3*r)) ≤ C') →
      C ≤ C' → Bridge allowed w P B U V → Window P → Window B → Disjoint U V →
      ∀ ⦃X Y : Set ℂ⦄, Window X → Window Y → X ⊆ U → Y ⊆ V →
      pinReading (Pinned.regionProfile (planeLaw ν)) N P B X Y ≤ w*C' := by
  obtain ⟨C,hC,h⟩ := exists_bridge_control ν
  refine ⟨C,hC,?_⟩
  intro allowed N w C' P B U V hN ha hc ht hp hb hd X Y hx hy hu hv
  exact ((h hN ha hc ht).mono (.of_forall (boxSample_mono N P B hd hu hv))).limit
    (pinSample_integrable _ hN hp hb hx hy) (boxSample_limit ν hN hp hb hx hy)

variable {ν : CriticalState} {t : ℕ → ℝ} {q : ℝ → ℝ → ℝ}

theorem Bridge.uniform_exterior (h : Bridge (AtRadius ν t q) w P B U V)
    (hp : Window P) (hb : Window B) (hd : Disjoint U V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ ⦃X Y : Set ℂ⦄,
      Window X → Window Y → X ⊆ U → Y ⊆ V →
      pinReading (Pinned.regionProfile (planeLaw ν)) (Real.exp (t n)) P B X Y ≤ w*C := by
  obtain ⟨C,hC,hc⟩ := exists_bridge_exterior ν
  let D := max C (q 3 3 + 1)
  have hD : q 3 3 < D := (lt_add_one _).trans_le (le_max_right _ _)
  let f (n : ℕ) (r : ℝ) := contact (planeEntropy ν) (Real.exp (t n)*r)
    (Real.exp (t n)*(3*r)) (Real.exp (t n)*(3*r)) ≤ D
  have hf (r : ℝ) (_ : 0 < r) (hr : AtRadius ν t q r) : ∀ᶠ n in atTop, f n r := by
    filter_upwards [(hr.contact 3 3 (by norm_num) (by norm_num)).eventually_le_const hD]
      with n hn
    unfold f
    rw [mul_left_comm _ (3:ℝ)]
    exact hn
  refine ⟨D,hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [h.eventually hf] with n hn
  exact hc (Real.exp_pos _) (fun _ _ hi => hi) (le_max_left _ _) hn hp hb hd

end UniqueCFT.Entropy.Sweep.Curve
end
