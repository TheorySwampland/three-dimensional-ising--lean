module

public import UniqueCFT.Lattice.Report.Collar.Prepared
public import UniqueCFT.Lattice.Report.Collar.Window

/-! Use a Gaussian volume report in each of the two endpoint annuli.
The second report screens the opposite orientation. Its support stays
inside the exterior record, independently of the shape of the host. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

open MeasureTheory Sharp UniqueCFT.Transfer

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {K : CorrelationKernel} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Copies P ν}
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open Entropy.Transfer (pair DensityLimit)
open Mixing (CrossRatioBound)

variable [IsProbabilityMeasure P] {U V J r b : ℕ → ℕ} {W : ℕ → Finset Site}
    {x y z x' y' C ε : ℝ}

private theorem zero_center (a : ℕ → ℝ) :
    Tendsto (fun n => latticePoint (a n) (0 : Site)) atTop (𝓝 (0 : Position)) := by
  have he (n : ℕ) : latticePoint (a n) (0 : Site) = 0 := by
    ext i
    simp [latticePoint]
  simp only [he]
  exact tendsto_const_nhds

/-- A fixed finite family of windows whose physical closures are
strictly inside the designated open annulus. -/
structure Probe (x y : ℝ) where
  dose : ℕ
  width : ℝ
  positive : 0 < width
  labels : Finset Site
  dose_pos : 1 ≤ dose
  reciprocal : ∃ m : ℕ, width = 1 / ((m : ℝ)+1)
  interior : Interior width labels 0 x y

def Probe.read (u : Probe x y) (ν : CriticalState) (ha : IsVanishingMesh a) (R : ℕ → ℕ)
    (n : ℕ) : SpinConfiguration → EuclideanSpace ℝ ↥u.labels :=
  tileSignal ν u.labels (ha.1 n) u.positive ((R n : ℝ)/u.dose)

theorem Windows.tests (h : Windows p a Z)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hx' : 0 < x') (hx : x' < x) (hy : 0 < y) (hy' : y < y')
    (hu : Physical a U x) (hv : Physical a V y)
    (hr : Physical a r x') (hb : Physical a b y')
    (hc : 0 ≤ C) (he : 0 < ε)
    (hp : ∀ᶠ n in atTop, Prepared ν (U n) (V n) (W n) (r n) (b n) C ε) :
    ∃ (L : Probe x' x) (D : Probe y y'),
      let S := fun n => box (U n)
      let T := fun n => W n \ box (V n)
      let s := L.read ν hμ.1 U
      let t := D.read ν hμ.1 b
      (∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C) ∧
      Tracks Z S T s t ∧
      ∀ᶠ n in atTop, ∃ G, Regular G ∧
        dist (remoteVector Z S T n) (C • testVector Z S T s t n G)^2 ≤
          C * ε + 2*C*(C*ε+C*ε) := by
  obtain ⟨M, f, hf, L, hm, hf', hi, hl⟩ := exists_interior_gap ν hμ.1
    (zero_center a) hx'.le hx hr hu he
  obtain ⟨N, g, hg, D, hn, hg', hj', hd⟩ := exists_interior_gap ν hμ.1
    (zero_center a) hy.le hy' hv hb he
  let s n := tileSignal ν L (hμ.1.1 n) hf ((U n : ℝ)/M)
  let t n := tileSignal ν D (hμ.1.1 n) hg ((b n : ℝ)/N)
  let S n := box (U n)
  let T n := W n \ box (V n)
  have hs : ∀ᶠ n in atTop, sensed L (a n) f ⊆ S n ∧ sensed D (a n) g ⊆ T n := by
    filter_upwards [hl, hd, hp] with n hl' hd' hp'
    constructor
    · intro j hj
      have ht := (hl'.1 j hj).2.le
      rw [sub_zero] at ht
      exact mem_box_iff_latticeRadius_le.mpr ht
    intro j hj
    obtain ⟨h₁, h₂⟩ := hd'.1 j hj
    rw [sub_zero] at h₁ h₂
    exact Finset.mem_sdiff.mpr ⟨hp'.1 (mem_box_iff_latticeRadius_le.mpr h₂.le),
      fun hx => h₁.not_ge (mem_box_iff_latticeRadius_le.mp hx)⟩
  have ht : Tracks Z S T s t :=
    ⟨hs.mono fun _ hu' => ⟨(reads_tileSignal _ _ _ _ _).mono hu'.1,
      (reads_tileSignal _ _ _ _ _).mono hu'.2⟩,
      h.first.signal hμ hK (hx'.trans hx) hu hm hf hf' L,
      h.first.signal hμ hK (hy.trans hy') hb hn hg hg' D,
      h.second.signal hμ hK (hy.trans hy') hb hn hg hg' D⟩
  have hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (S n) (T n)) C := by
    filter_upwards [hp] with n hn'
    obtain ⟨_, hw, _⟩ := hn'.2.2
    exact hw.original
  refine ⟨⟨M, f, hf, L, hm, hf', hi⟩, ⟨N, g, hg, D, hn, hg', hj'⟩, hcr, ht, ?_⟩
  change ∀ᶠ n in atTop, ∃ G, Regular G ∧
    dist (remoteVector Z S T n) (C • testVector Z S T s t n G)^2 ≤ _
  filter_upwards [hl, hd, hp, hs, ht.support] with n hl' hd' hp' hs' ht'
  obtain ⟨_, hsmall, H, hw, hj⟩ := hp'
  have hp₁ := hl'.2 (box (r n)) H (S n ∪ H)
    (fun _ hi => inner_distance hi) (fun i hi => (hj i hi).1)
    (hw.inner.trans Finset.subset_union_left) Finset.subset_union_right
    (hs'.1.trans Finset.subset_union_left)
  have hp₂ := hd'.2 H (W n \ box (b n)) (T n ∪ H)
    (fun i hi => (hj i hi).2) (fun _ hi => (outer_distance hi).le)
    Finset.subset_union_right (hw.outer.trans Finset.subset_union_left)
    (hs'.2.trans Finset.subset_union_left)
  obtain ⟨G, hG, hu'⟩ := hw.test (Z.draw ν S T n) ht'.1 ht'.2 hp₁ hp₂
  exact ⟨G, hG, hu'.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsmall hc) _)⟩

theorem Windows.estimated (h : Windows p a Z)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hx' : 0 < x') (hx : x' < x) (hy : 0 < y) (hy' : y < y')
    (hu : Physical a U x) (hv : Physical a V y)
    (hr : Physical a r x') (hb : Physical a b y')
    (hc : 0 ≤ C) (he : 0 < ε)
    (hp : ∀ᶠ n in atTop, Prepared ν (U n) (V n) (W n) (r n) (b n) C ε) :
    Estimated (remoteVector Z (fun n => box (U n)) (fun n => W n \ box (V n)))
      (C * ε + 2*C*(C*ε+C*ε)) := by
  obtain ⟨_, _, hcr, ht, htest⟩ := h.tests hμ hK hx' hx hy hy' hu hv hr hb hc he hp
  exact ht.estimated hc hcr htest

end UniqueCFT.Report.Collar
end
