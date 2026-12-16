module

public import UniqueCFT.Lattice.Contact.Definition
public import UniqueCFT.Lattice.Contact.Observed
public import UniqueCFT.Lattice.ExternalField.PinFactor
import NonGaussianQFT.Deletion.DSSInfluence

/-! Pinning limits and two positive sources in a finite network. The
pinning sets can overlap and each can be smaller than its containing cube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open Filter Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open UniqueCFT.Mixing

universe u
variable {V : Type u} [Fintype V] {J : V → V → ℝ} {h k : V → ℝ}
    {o : Site} {s K D : ℕ} {C : ℝ} {ν : CriticalState} {x : V}

/-- Magnetization after the spins on the designated sites are fixed to plus. -/
def plusMean (J : V → V → ℝ) (S : Finset V) (x : V) : ℝ :=
  observed J S (fun _ => true) (fun σ => sgn (σ x)) /
    observed J S (fun _ => true) (fun _ => 1)

/-- Arbitrary prescribed spins are recovered by signed pinning fields. -/
theorem tendsto_pattern_average (J : V → V → ℝ) (S : Finset V)
    (w : ↥S → Bool) (F : (V → Bool) → ℝ) :
    Tendsto (fun t => average J (patternField S w t) F) atTop
      (𝓝 (observed J S w F / observed J S w (fun _ => 1))) := by
  have ht (G : (V → Bool) → ℝ) :
      Tendsto (fun t : ℝ => Real.exp (-t * S.card) * ∑ σ, mass J (patternField S w t) σ * G σ)
        atTop (𝓝 (observed J S w G)) := by
    simp only [observed, Finset.mul_sum]
    apply tendsto_finsetSum
    intro σ _
    have hl := (tendsto_const_nhds (x := mass J 0 σ * G σ)).mul (tendsto_pinFactor S w σ)
    rw [mul_ite, mul_one, mul_zero] at hl
    refine hl.congr fun t => ?_
    rw [pinFactor, ← zero_add (patternField S w t), mass_field_add]
    simp only [Pi.zero_apply, Pi.add_apply, zero_add]
    ring
  refine ((ht F).div (ht (fun _ => 1)) (observed_pos J S w).ne').congr fun t => ?_
  simp only [Pi.div_apply, mul_one, mul_div_mul_left _ _ (Real.exp_pos _).ne', average, part]

theorem tendsto_plusMean (J : V → V → ℝ) (S : Finset V) (x : V) :
    Tendsto (fun t => mean J (pinField S t) x) atTop (𝓝 (plusMean J S x)) := by
  simpa only [patternField_const, show sgn true = 1 from rfl, one_mul, mean, plusMean] using
    tendsto_pattern_average J S (fun _ => true) (fun σ => sgn (σ x))

/-- DSS applied in both directions gives subadditivity with constant one. -/
theorem mean_subadditive (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h) (hk : 0 ≤ k) (x : V) :
    mean J (h + k) x ≤ mean J h x + mean J k x := by
  have h₁ := influence J hJ k h hh x
  have h₂ := influence J hJ h k hk x
  rw [add_comm k h, ← neg_sub h k, mean_neg, mean_neg] at h₁
  rw [mean_neg] at h₂
  linarith only [h₁, h₂]

/-- Simultaneous pinning on two blocks costs at most the sum of the
two separately pinned magnetizations. -/
theorem plusMean_union_le [DecidableEq V] (hJ : ∀ i j, 0 ≤ J i j) (S T : Finset V) (x : V) :
    plusMean J (S ∪ T) x ≤ plusMean J S x + plusMean J T x := by
  apply le_of_tendsto_of_tendsto (tendsto_plusMean J _ x)
    ((tendsto_plusMean J _ x).add (tendsto_plusMean J _ x))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine (mean_mono J hJ _ _ ?_ x).trans
    (mean_subadditive hJ (pinField_nonneg S ht) (pinField_nonneg T ht) x)
  intro i
  by_cases hi : i ∈ S <;> by_cases hj : i ∈ T <;>
    simp [pinField, hi, hj, ht]

/-- Transfer the finite-field comparison to a fixed positive condition
on any subset of the source cube. -/
theorem MeanBound.plus (m : MeanBound.{u} ν K D C)
    (hJ : ∀ i j, 0 ≤ J i j) {a : Site → V}
    (hs : 0 < s) (H : Intact J a o (K * s)) (hx : Outside a o (K * s) x)
    {S : Finset V} (hS : ∀ v ∈ S, ∃ i, latticeRadius (i - o) ≤ s ∧ a i = v) :
    plusMean J S x ≤ C / volumeScale ν s *
        ∑ i ∈ evenCube o (3 * (D * s)), correlation J 0 x (a i) := by
  apply le_of_tendsto (tendsto_plusMean J _ x)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  refine m J hJ a o s x hs H hx _ (pinField_nonneg S ht) ?_
  intro v hv
  apply ite_eq_right
  intro hi
  obtain ⟨i, hi', he⟩ := hS _ hi
  exact hv i hi' he

/-- Two full layers, with arbitrary couplings outside the two buffers.
The conclusion does not require an interchange symmetry. -/
theorem MeanBound.plus_union [DecidableEq V] (m : MeanBound.{u} ν K D C)
    (hJ : ∀ i j, 0 ≤ J i j) {a b : Site → V} (hs : 0 < s)
    (Ha : Intact J a o (K * s)) (Hxa : Outside a o (K * s) x)
    (Hb : Intact J b o (K * s)) (Hxb : Outside b o (K * s) x)
    {S T : Finset V} (hS : ∀ v ∈ S, ∃ i, latticeRadius (i - o) ≤ s ∧ a i = v)
    (hT : ∀ v ∈ T, ∃ i, latticeRadius (i - o) ≤ s ∧ b i = v) :
    plusMean J (S ∪ T) x ≤ C / volumeScale ν s *
      ∑ i ∈ evenCube o (3 * (D * s)), (correlation J 0 x (a i) + correlation J 0 x (b i)) := by
  rw [Finset.sum_add_distrib, mul_add]
  exact (plusMean_union_le hJ S T x).trans
    (add_le_add (m.plus hJ hs Ha Hxa hS) (m.plus hJ hs Hb Hxb hT))

end UniqueCFT.Contact
end
