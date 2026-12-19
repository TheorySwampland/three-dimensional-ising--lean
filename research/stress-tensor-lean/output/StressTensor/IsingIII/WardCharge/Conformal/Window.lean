module

public import StressTensor.IsingIII.WardCharge.Conformal.Cutoff
public import StressTensor.IsingIII.WardCharge.Conformal.Integral
public import StressTensor.IsingIII.WardCharge.Endpoint
import StressTensor.Primary.Similarity
import UniqueCFT.Conformal.Flow

/-! Open neighborhoods for joint motion of separated configurations and
the two endpoints of a fusing pair. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {q e f : Point 2}
    {χ : RealTest} {g : Generator} {K : MixedKernel} {Δ c : ℝ}

theorem separated_window (hs : IsSeparated x y) (hx : ConstantNear χ x)
    (hy : ConstantNear χ y) (g : Generator) :
    ∀ u ∈ tsupport (strainWindow g χ), IsSeparated (Fin.cons u x) y := by
  intro u hu
  refine Conservation.head_separated_iff.mpr ⟨hs, ?_, ?_⟩
  · intro i hi
    exact outside_window g (hx i).choose_spec (hi.symm ▸ hu)
  · intro i hi
    exact outside_window g (hy i).choose_spec (hi.symm ▸ hu)

theorem separated_open (k m : ℕ) :
    IsOpen {z : Config 2 k × Config 2 m | IsSeparated z.1 z.2} :=
  (UniqueCFT.isOpen_distinct_config _).preimage (Fin.continuous_append _ _)

theorem nearby_constant (hx : ConstantNear χ x) :
    ∀ᶠ z in 𝓝 x, ConstantNear χ z := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨a,ha⟩ := hx i
  filter_upwards [(continuous_apply i |>.tendsto x).eventually ha.eventuallyEq_nhds] with z hz
  exact ⟨a,hz⟩

theorem nearby (hs : IsSeparated x y) (hx : ConstantNear χ x) (hy : ConstantNear χ y) :
    ∀ᶠ z : Config 2 k × Config 2 m in 𝓝 (x,y),
      IsSeparated z.1 z.2 ∧ ConstantNear χ z.1 ∧ ConstantNear χ z.2 :=
  (show ∀ᶠ z : Config 2 k × Config 2 m in 𝓝 (x,y), IsSeparated z.1 z.2 from
    (separated_open _ _).mem_nhds hs).and
      (((continuous_fst.tendsto (x,y)).eventually (nearby_constant hx)).and
        ((continuous_snd.tendsto (x,y)).eventually (nearby_constant hy)))

theorem nearby_head (hs : IsSeparated (Fin.cons q x) y) :
    ∀ᶠ z : Config 2 k × Config 2 m in 𝓝 (x,y), IsSeparated (Fin.cons q z.1) z.2 := by
  have ht : Continuous (fun z : Config 2 k × Config 2 m =>
      ((Fin.cons q z.1 : Config 2 (k+1)), z.2)) :=
    (continuous_const.finCons (A := fun _ : Fin (k+1) => Point 2) continuous_fst).prodMk
      continuous_snd
  exact (ht.tendsto (x,y)) ((separated_open _ _).mem_nhds hs)

theorem nearby_ends (hs : IsSeparated (Fin.cons q x) y)
    (hx : ConstantNear χ (Fin.cons q x)) (hy : ConstantNear χ y) (he : radius e = 1) :
    ∀ᶠ z : ℝ × (Config 2 k × Config 2 m) in (𝓝[>] 0) ×ˢ 𝓝 (x,y),
      IsSeparated z.2.1 (ends z.2.2 q e z.1) ∧ ConstantNear χ z.2.1 ∧
        ConstantNear χ (ends z.2.2 q e z.1) := by
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 (x,y)
  have ht : Tendsto (fun z : ℝ × (Config 2 k × Config 2 m) => (z.1 / 2) • e) l (𝓝 0) := by
    have h : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    simpa using (h.div_const 2).smul_const e
  have hz : Tendsto Prod.snd l (𝓝 (x,y)) := tendsto_snd
  have h₁ := (tendsto_const_nhds (x := q)).add ht
  have h₂ := (tendsto_const_nhds (x := q)).sub ht
  rw [add_zero] at h₁
  rw [sub_zero] at h₂
  have hu : ∀ᶠ w : Point 2 × (Config 2 k × Config 2 m) in 𝓝 (q,x,y),
      IsSeparated (Fin.cons w.1 w.2.1) w.2.2 := by
    have hw : Continuous (fun w : Point 2 × (Config 2 k × Config 2 m) =>
        ((Fin.cons w.1 w.2.1 : Config 2 (k+1)), w.2.2)) :=
      (continuous_fst.finCons (A := fun _ : Fin (k+1) => Point 2) continuous_snd.fst).prodMk
        continuous_snd.snd
    exact (hw.tendsto (q,x,y)) ((separated_open _ _).mem_nhds hs)
  obtain ⟨b,hb⟩ := hx 0
  rw [Fin.cons_zero] at hb
  have hpos : ∀ᶠ z : ℝ × (Config 2 k × Config 2 m) in l, 0 < z.1 :=
    tendsto_fst.eventually (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin)
  filter_upwards [hpos, (h₁.prodMk_nhds hz).eventually hu, (h₂.prodMk_nhds hz).eventually hu,
    h₁.eventually hb.eventuallyEq_nhds, h₂.eventually hb.eventuallyEq_nhds,
    hz.fst_nhds.eventually (nearby_constant hx.tail),
    hz.snd_nhds.eventually (nearby_constant hy)] with z hr ha hd ha' hd' hx' hy'
  exact ⟨Primary.separated_magnetic_pair ha hd (Primary.ends_distinct he q (half_pos hr)),
    hx', (hy'.cons hd').cons ha'⟩

end StressTensor.IsingIII.WardCharge.Conformal
end
