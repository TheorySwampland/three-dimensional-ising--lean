module

public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Ball
public import StressTensor.IsingIII.RadialSpin.Odd.Density.Main
import StressTensor.IsingIII.RadialSpin.Odd.Partition.Main
import StressTensor.IsingIII.RadialSpin.Odd.Functional.Combination

/-! Isolate each magnetic point by its own cutoff and use weak
conservation in the remaining region. The inner density argument
retains the same arbitrary exterior vector throughout. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Field μ} {χ : RealTest} {u : Space μ}
    {F G : Ambient μ} {n : ℕ} {y : Config 2 n}

private theorem compact_sum (f : Fin n → RealTest) (hc : ∀ i, HasCompactSupport ⇑(f i))
    (I : Finset (Fin n)) : HasCompactSupport ⇑(∑ i ∈ I, f i) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact HasCompactSupport.zero
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (hc i).add ih

theorem Neutral.product (h : Neutral hμ hcf.1 d J u χ)
    (hJ : Conserved hμ hcf.1 d J) (hχ : Cutoff χ) (hu : Mode hcf.1 Δ u)
    (hs : 0 < s) (hb : s ≤ 1/1024) (hG : G ∈ localSpace μ (outside 1))
    (i j : Fin 3) (hy : Function.Injective y) (hi : ∀ k, y k ∈ inside (1/16)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Odd.rotation hμ hcf.1 d J s χ
      (Density.magneticProduct hμ hcf.1 u hu y r) G i j = 0 := by
  obtain ⟨R, hR, _, hp⟩ := magnetic_partition hμ hcf.1 hχ hy hi hu hG
  let f := fun k => rescale χ (y k) R hχ.compact hR
  have hc (k) : HasCompactSupport ⇑(f k) := rescale_compact (y k) hχ.compact hR
  have hsum := compact_sum f hc Finset.univ
  filter_upwards [hp, Ioo_mem_nhdsGT hs] with r he hrs
  obtain ⟨hr, hl, hf, hx, hk⟩ := he
  have hF := Density.magneticProduct_local hμ hcf.1 hu hr hf
  rw [← rotation_pair hμ hcf hJ.mode hχ hr hrs.2.le hb hF hG]
  have hz := rotation_zero hμ hcf hJ hr (χ := χ - ∑ k, f k) (hχ.compact.sub hsum)
    (Density.magneticProduct_bounded hμ hcf.1 hu y r)
    (fun x h' => (hx x h').1) (fun x h' => (hx x h').2) i j
  rw [rotation_sub hμ hcf.1 hJ.mode _ hχ.compact hsum,
    rotation_sum hμ hcf.1 hJ.mode _ Finset.univ f (fun k _ => hc k)] at hz
  refine (sub_eq_zero.mp hz).trans (Finset.sum_eq_zero fun k _ => ?_)
  obtain ⟨H, hH, he'⟩ := hk k
  exact h.isolated hμ hcf.1 hJ.mode hχ hR hr hl hH he' i j

/-- On a fixed annulus the vanishing charge extends to all local inner
and outer L² readings. Neither reading is required to be bounded. -/
theorem Neutral.local_rotation (h : Neutral hμ hcf.1 d J u χ)
    (hJ : Conserved hμ hcf.1 d J) (hχ : Cutoff χ) (hu : Mode hcf.1 Δ u)
    (hu' : Color.Reads (Shear.Element.point hμ hcf.1 u))
    (hs : 0 < s) (hb : s ≤ 1/1024) (hF : F ∈ localSpace μ (inside (1/16)))
    (hG : G ∈ localSpace μ (outside 1)) (i j : Fin 3) :
    Odd.rotation hμ hcf.1 d J s χ F G i j = 0 := by
  let A := (rotationMap hμ hcf.1 hJ.mode s hχ.compact i j).flip G
  have hr : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  have hU : IsOpen (inside (1/16)) := isOpen_lt hr continuous_const
  exact Density.of_functional hμ hcf hu hu' hU A
    (rotation_cutoff_left hμ hcf.1 hJ.mode hs hb hχ i j hG)
    (fun _ _ hy hi => h.product hμ hcf hJ hχ hu hs hb hG i j hy hi) F hF

end StressTensor.IsingIII.RadialSpin.Odd
end
