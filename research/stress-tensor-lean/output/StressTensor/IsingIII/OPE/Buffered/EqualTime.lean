module

public import StressTensor.IsingIII.OPE.Buffered.Norm
import Mathlib.Tactic.Linarith

/-! All strictly ordered products approaching a horizontal pair
converge in operator norm, independently of the intermediate cut. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open KernelScale (space)
open Joint
open UniqueCFT UniqueCFT.GNS.Spectrum RealTime
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C d ρ ε : ℝ} {p : NormalizationTest} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : RealTime.Source h p ha)
    {ℓ : ℝ × ℝ} {T : StressInsertion}

variable (M : RealTime.Unit.Model μ R p) {r s t : ℝ}

/-- An ordered product in either orientation. Its inner plane is
arbitrary. No value at coincident times is assigned by this predicate. -/
def IsOrderedProduct (h : IsMagneticCFTLimit ν z μ R Δ) (ha : IsVanishingMesh a)
    (M : RealTime.Unit.Model μ R p) (y : Place) (e : Point 2) (s t r : ℝ)
    (A : GNS.space R →L[ℂ] GNS.space R) : Prop :=
  ∃ v : Point 2, (v = e ∨ v = -e) ∧
    ∃ (m : ℝ) (hl : -s < minusSite y v r 0) (h₁ : minusSite y v r 0 < m)
      (h₂ : m < plusSite y v r 0) (hu : plusSite y v r 0 < t),
      A = r ^ (2 * Δ) • orderedPair h ha M (minusSite y v r) (plusSite y v r) hl h₁ h₂ hu

theorem ordered_of_distinct (y : Place) (e : Point 2) (he : radius e = 1)
    (h₀ : e 0 ≠ 0) (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t) :
    IsOrderedProduct h ha M y e s t r (dampedPair D M y e s t r) := by
  obtain ⟨v,hv,hv₁,hv₀,hA⟩ := ordered_orientation D M y e he h₀ hr hs ht
  exact ⟨v,hv,0,left_gap y hv₁ hr hs,minus_before y hr hv₀,plus_after y hr hv₀,
    right_gap y hv₁ hr ht,hA⟩

theorem ordered_eq_damped (y : Place) (e : Point 2) (he : radius e = 1)
    (hr : 0 < r) (hs : r ≤ s) (ht : r ≤ t)
    {A : GNS.space R →L[ℂ] GNS.space R} (hA : IsOrderedProduct h ha M y e s t r A) :
    A = dampedPair D M y e s t r := by
  obtain ⟨v,hv,m,hl,h₁,h₂,hu,rfl⟩ := hA
  rcases hv with rfl | rfl
  · exact (dampedPair_ordered D M y _ he hr hs ht h₁ h₂).symm
  have hn : radius (-e) = 1 := by simpa [radius] using he
  exact (dampedPair_ordered D M y (-e) hn hr hs ht h₁ h₂).symm.trans
    (dampedPair_neg D M y e s t hr)

/-- Both the centers and the time directions may move. Each inner cut
may depend on the index. This gives the same norm limit even when the
two limiting magnetic times coincide. -/
theorem tendsto_ordered {ι : Type*} {l : Filter ι}
    {y : Place} {e : Point 2} {u : ι → Place} {v : ι → Point 2}
    {A : ι → GNS.space R →L[ℂ] GNS.space R}
    (hr : 0 < r) (hs : 2*r < s) (ht : 2*r < t) (he : radius e = 1)
    (hy : Tendsto u l (𝓝 y)) (hv : Tendsto v l (𝓝 e))
    (hA : ∀ᶠ i in l, radius (v i) = 1 ∧ IsOrderedProduct h ha M (u i) (v i) s t r (A i)) :
    Tendsto A l (𝓝 (dampedPair D M y e s t r)) := by
  have hlim : Tendsto (fun i => (u i,v i)) l
      (𝓝[{z : Place × Point 2 | radius z.2 = 1}] (y,e)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy.prodMk_nhds hv, hA.mono fun _ h' => h'.1⟩
  refine (((dampedPair_joint D M hr hs ht) (y,e) he).tendsto.comp hlim).congr' ?_
  filter_upwards [hA] with i hi
  exact (ordered_eq_damped D M _ _ hi.1 hr (by linarith) (by linarith) hi.2).symm

/-- Existence of strictly ordered approximants at every unit direction. -/
theorem exists_ordered_limit (y : Place) (e : Point 2) (he : radius e = 1)
    (hr : 0 < r) (hs : 2*r < s) (ht : 2*r < t) :
    ∃ (v : ℕ → Point 2) (A : ℕ → GNS.space R →L[ℂ] GNS.space R),
      (∀ i, radius (v i) = 1 ∧ v i 0 ≠ 0 ∧ IsOrderedProduct h ha M y (v i) s t r (A i)) ∧
      Tendsto v atTop (𝓝 e) ∧ Tendsto A atTop (𝓝 (dampedPair D M y e s t r)) := by
  obtain ⟨v,hv,hlim⟩ := exists_approach e he
  let A i := dampedPair D M y (v i) s t r
  have ho (i) : IsOrderedProduct h ha M y (v i) s t r (A i) :=
    ordered_of_distinct D M y _ (hv i).1 (hv i).2 hr (by linarith) (by linarith)
  exact ⟨v,A,fun i => ⟨(hv i).1,(hv i).2,ho i⟩,hlim,
    tendsto_ordered D M hr hs ht he tendsto_const_nhds hlim
      (Eventually.of_forall fun i => ⟨(hv i).1,ho i⟩)⟩

/-- To identify a continuous separated reading, one strictly interior
cut for each unequal-time direction suffices. -/
theorem matrix_on_sphere (y : Place) (hr : 0 < r) (hs : 2*r < s) (ht : 2*r < t)
    (ξ η : GNS.space R) {K : Point 2 → ℂ} (hK : ContinuousOn K {e | radius e = 1})
    (hstrict : ∀ e, radius e = 1 → e 0 ≠ 0 → ∃ A, IsOrderedProduct h ha M y e s t r A ∧
      K e = ⟪ξ, A η⟫_ℂ) (e : Point 2) (he : radius e = 1) :
    K e = ⟪ξ, dampedPair D M y e s t r η⟫_ℂ := by
  have hc : ContinuousOn (fun v => ⟪ξ, dampedPair D M y v s t r η⟫_ℂ)
      {v | radius v = 1} :=
    continuousOn_const.inner ((dampedPair_continuous D M y hr hs ht).clm_apply continuousOn_const)
  refine eq_on_sphere hK hc ?_ e he
  intro v hv hv₀
  obtain ⟨A,hA,hv'⟩ := hstrict v hv hv₀
  rw [hv', ordered_eq_damped D M y v hv hr (by linarith) (by linarith) hA]

end StressTensor.IsingIII.OPE.Buffered
end
