module

public import NonzeroQFT.MirrorGeometry
public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.SelectionMirrorComparison
public import NonzeroQFT.SelectionMirrorFinite

/-! Passage of mirror two-point comparisons to the critical free state. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- In finite free boxes, reflecting one of two sites across a native plane lowers
their two-point function when the two sites start on the same side. -/
def FiniteMirrorComparison (β : ℝ) (θ : Site → Site) (side : Site → Prop) : Prop :=
  ∀ (r : ℕ) (x y : Site), x ∈ box r → y ∈ box r → side x → side y →
    boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ (θ y)) ≤
      boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y)

/-- A native free-box mirror inequality passes to the infinite free state. -/
theorem CriticalState.mirror_compare_of_box (ν : CriticalState)
    {θ : Site → Site} {side : Site → Prop} (h : FiniteMirrorComparison criticalBeta θ side)
    (x y : Site) (hx : side x) (hy : side y) :
    spinCorrelation ν (θ y - x) ≤ spinCorrelation ν (y - x) := by
  rw [← ν.correlate x (θ y), ← ν.correlate x y]
  apply le_of_tendsto_of_tendsto (ν.property.tendsto_pair x (θ y))
    (ν.property.tendsto_pair x y)
  filter_upwards [eventually_subset_box ({x, y} : Finset Site)] with r hr
  exact h r x y (hr (by simp)) (hr (by simp)) hx hy

/-- Stationarity transports the native mirror inequality by an arbitrary lattice translation. -/
theorem CriticalState.translated_mirror_compare_of_box (ν : CriticalState)
    {θ : Site → Site} {side : Site → Prop} (h : FiniteMirrorComparison criticalBeta θ side)
    (d x y : Site) (hx : side (x - d)) (hy : side (y - d)) :
    spinCorrelation ν (θ (y - d) + d - x) ≤ spinCorrelation ν (y - x) := by
  have hl : θ (y - d) - (x - d) = θ (y - d) + d - x := by abel
  have hr : y - d - (x - d) = y - x := by abel
  simpa only [hl, hr] using ν.mirror_compare_of_box h (x - d) (y - d) hx hy

/-- Any lattice translate of a native mirror gives the same-side inequality
for the infinite critical two-point function. -/
theorem LatticeMirror.spinCorrelation_translated_reflect_le (m : LatticeMirror) (ν : CriticalState)
    (d x y : Site) (hx : 0 ≤ m.height (x - d)) (hy : 0 ≤ m.height (y - d)) :
    spinCorrelation ν (m.site (y - d) + d - x) ≤ spinCorrelation ν (y - x) := by
  apply ν.translated_mirror_compare_of_box
    (θ := m.site) (side := fun u => 0 ≤ m.height u) _ d x y hx hy
  intro r u v _ _ hu hv
  exact m.boxExpectation_localSpin_mul_reflect_le (r := r) criticalBeta_nonneg u v hu hv

/-- Coordinate and exchange mirrors through the origin yield translated comparisons
with the origin on the near side. -/
theorem siteMirrorComparison_of_box (ν : CriticalState)
    (hcoord : ∀ i : Fin 3, FiniteMirrorComparison criticalBeta (reflectSite i) (fun x => 0 ≤ x i))
    (hdiag : ∀ i j : Fin 3, i ≠ j → FiniteMirrorComparison criticalBeta
      (fun x a => x (Equiv.swap i j a)) (fun x => x i ≤ x j)) :
    SiteMirrorComparison ν := by
  constructor
  · intro x i k hk hx
    let d : Site := Pi.single i k
    let v := x - d
    have hd : 0 ≤ d i := by simpa [d] using hk
    have hv : 0 ≤ v i := by simpa [v, d] using sub_nonneg.mpr hx
    have h := ν.mirror_compare_of_box (hcoord i) d v hd hv
    have hfar : reflectSite i v - d = reflectSite i x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Pi.sub_apply, reflectSite_apply, Function.update_self, v, d, Pi.single_eq_same]
        omega
      · simp [reflectSite_apply, v, d, hj]
    have hnear : v - d = reflectSite i (Function.update x i (2*k - x i)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Pi.sub_apply, reflectSite_apply, Function.update_self, v, d, Pi.single_eq_same]
        omega
      · simp [reflectSite_apply, v, d, hj]
    rw [hfar, hnear] at h
    simpa only [reflectSite_apply, ν.spinCorrelation_reflect] using h
  · intro x i j hij k hk hx
    let d : Site := Pi.single i k
    let u : Site := -d
    let v : Site := fun a => (x-d) (Equiv.swap i j a)
    have hu : u i ≤ u j := by simpa [u, d, Pi.single_eq_of_ne hij.symm] using hk
    have hv : v i ≤ v j := by
      simp [v, d, Pi.single_eq_of_ne hij.symm]
      omega
    have h := ν.mirror_compare_of_box (hdiag i j hij) u v hu hv
    have hfar : (fun a => v (Equiv.swap i j a)) - u = x := by
      funext a
      simp [v, u]
    have hnear : v - u = Function.update (Function.update x i (x j + k)) j (x i - k) := by
      funext a
      by_cases hai : a = i
      · subst a
        simp [d, u, v, hij]
      by_cases haj : a = j
      · subst a
        simp [d, u, v, Pi.single_eq_of_ne hij.symm]
      · simp [d, u, v, hai, haj, Equiv.swap_apply_of_ne_of_ne hai haj]
    simpa only [hfar, hnear] using h

/-- The critical free state obeys comparison across every lattice translate of
the coordinate mirrors and the mirrors exchanging two coordinates. -/
theorem CriticalState.siteMirrorComparison (ν : CriticalState) : SiteMirrorComparison ν := by
  apply siteMirrorComparison_of_box ν
  · intro i r x y _ _ hx hy
    exact (coordinateMirror i).boxExpectation_localSpin_mul_reflect_le
      (r := r) criticalBeta_nonneg x y hx hy
  · intro i j hij r x y _ _ hx hy
    let m := diagonalMirror j i hij.symm
    have h := m.boxExpectation_localSpin_mul_reflect_le (r := r)
      criticalBeta_nonneg x y (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
    have hm : m.site y = fun a => y (Equiv.swap i j a) := by
      funext a
      change y (Equiv.swap j i a) = y (Equiv.swap i j a)
      rw [Equiv.swap_comm j i]
    simpa only [hm] using h

end ConstructiveQFT.Model.Ising3D.ScalingLimit
