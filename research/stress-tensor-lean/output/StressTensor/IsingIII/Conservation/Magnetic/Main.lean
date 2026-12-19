module

public import StressTensor.IsingIII.Conservation.Scaling
public import StressTensor.IsingIII.Conservation.Magnetic.Velocity
import NonzeroQFT.SelectionSupport
import NonzeroQFT.Magnetization

/-! # Disjoint magnetic windows with independently prescribed speeds -/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_box_of_hasCompactSupport rawMagnetization_apply_eq_tsum)

open scoped Classical in
/-- The sites where a physical test is nonzero at a positive spacing. -/
def meshSupport (a : ℝ) (f : RealTest) : Finset Site :=
  if h : {x : Site | f (latticePoint a x) ≠ 0}.Finite then h.toFinset else ∅

theorem mem_meshSupport {a : ℝ} (ha : 0 < a) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (x : Site) :
    x ∈ meshSupport a f ↔ f (latticePoint a x) ≠ 0 := by
  obtain ⟨r, hr⟩ := exists_box_of_hasCompactSupport ha hf
  have h : {x : Site | f (latticePoint a x) ≠ 0}.Finite :=
    (box r).finite_toSet.subset fun y hy => by_contra fun he => hy (hr y he)
  rw [meshSupport, dite_eq_left h, Set.Finite.mem_toFinset]
  rfl

theorem reads_magnetic {a : ℝ} (ha : 0 < a) {f : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    Reads (meshSupport a f) (fun σ => rawMagnetization a σ f) := by
  intro σ τ h
  change rawMagnetization a σ f = rawMagnetization a τ f
  refine (rawMagnetization_apply_eq_tsum ha σ f).trans
    (Eq.trans ?_ (rawMagnetization_apply_eq_tsum ha τ f).symm)
  apply tsum_congr
  intro x
  by_cases hx : x ∈ meshSupport a f
  · have he : spinValue σ x = spinValue τ x := by simp only [spinValue, h x hx]
    exact congrArg (fun y : ℝ => a ^ 3 * y * f (latticePoint a x)) he
  have he := not_not.mp (mt (mem_meshSupport ha hf x).mpr hx)
  change a ^ 3 * spinValue σ x * f (latticePoint a x) =
    a ^ 3 * spinValue τ x * f (latticePoint a x)
  rw [he, mul_zero, mul_zero]

/-- An arbitrary function of two actual magnetization windows. Mesh
normalisations can be included independently in this function. -/
def magneticPair (a : ℝ) (f g : RealTest) (H : ℝ → ℝ → ℝ) : Reading :=
  fun σ => H (rawMagnetization a σ f) (rawMagnetization a σ g)

theorem reads_magneticPair {a : ℝ} (ha : 0 < a) {f g : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (H : ℝ → ℝ → ℝ) :
    Reads (meshSupport a f ∪ meshSupport a g) (magneticPair a f g H) := by
  intro σ τ he
  exact congrArg₂ H (reads_magnetic ha hf σ τ fun p hp => he p (Finset.mem_union_left _ hp))
    (reads_magnetic ha hg σ τ fun p hp => he p (Finset.mem_union_right _ hp))

private theorem on_support {a δ u : ℝ} (ha : 0 < a) (hδ : 0 < δ) {f w : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hw : ∀ x ∈ tsupport (f : Point 2 → ℝ), ∀ y, dist y x ≤ δ → w y = u) :
    PhysicalFlat δ a (meshSupport a f) (fun p => w (latticePoint a p)) := by
  intro p hp y hy
  have hx : latticePoint a p ∈ tsupport (f : Point 2 → ℝ) :=
    subset_closure ((mem_meshSupport ha hf p).mp hp)
  exact (hw _ hx _ hy).trans (hw _ hx _ (by simpa using hδ.le : dist (latticePoint a p)
    (latticePoint a p) ≤ δ)).symm

/-- Two disjoint magnetic windows can be tested with arbitrary separate
translation speeds by a single smooth compactly supported velocity.
The same velocity works for all meshes, currents, probe functions and
renormalisations. -/
theorem two_magnetic_windows {f g : RealTest}
    (hf : HasCompactSupport (f : Point 2 → ℝ)) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hd : Disjoint (tsupport (f : Point 2 → ℝ)) (tsupport (g : Point 2 → ℝ))) (u v : ℝ) :
    ∃ (w : RealTest) (δ : ℝ), HasCompactSupport (w : Point 2 → ℝ) ∧ 0 < δ ∧
      (∀ x ∈ tsupport (f : Point 2 → ℝ), ∀ y, dist y x ≤ δ → w y = u) ∧
      (∀ x ∈ tsupport (g : Point 2 → ℝ), ∀ y, dist y x ≤ δ → w y = v) ∧
      ∀ (ν : CriticalState) {m : ℝ → ℕ} {J : ℝ → Fin 3 → Reading},
      Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0) →
      (∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i, Reads (box (m a)) (J a i)) ∧
        Contact criticalBeta (m a) (divergence (J a))) →
      ∀ (H : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
        c a * (∫ σ, response (J a) (magneticPair a f g (H a)) (meshSupport a w)
          (fun p => w (latticePoint a p)) σ ∂ν.val.toMeasure) = 0 := by
  obtain ⟨w, δ, hw, hδ, hu, hv⟩ := two_velocities hf hg hd u v
  refine ⟨w, δ, hw, hδ, hu, hv, ?_⟩
  intro ν m J hm hj H c
  apply eventually_relative_translation ν (S := fun a => meshSupport a f ∪ meshSupport a g)
    hδ hm _ c
  filter_upwards [hj, self_mem_nhdsWithin] with a hJ (ha : 0 < a)
  refine ⟨hJ.1, hJ.2, reads_magneticPair ha hf hg _, ?_, ?_⟩
  · exact fun p hp => not_not.mp (mt (mem_meshSupport ha hw p).mpr hp)
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact on_support ha hδ hf hu p h
  exact on_support ha hδ hg hv p h

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling
