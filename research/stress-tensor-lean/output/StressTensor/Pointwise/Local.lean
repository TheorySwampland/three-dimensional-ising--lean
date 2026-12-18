module

public import StressTensor.Pointwise.Gap
import NonzeroQFT.AngularDensityUniqueness

/-! Uniformity for real centres in a neighbourhood of a fixed cut. Positive
words stay in their own half-space, so only continuity off the diagonals is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.OsterwalderSchraderAxiom (timeReflection timeReflectionN)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open scoped Topology

variable {K : MixedKernel} {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {k m : ℕ} {S : Set (Fin k)} {T : Set (Fin m)}
    {x : Config 2 k} {y : Config 2 m} {a b : ℝ}

theorem open_separated (k m : ℕ) :
    IsOpen {p : Config 2 k × Config 2 m | IsSeparated p.1 p.2} :=
  (isOpen_setOf_injective_config 2 (k+m)).preimage (Fin.continuous_append k m)

theorem continuous_mass (hc : Primary.Regular K)
    (w : PositiveWord) :
    ContinuousAt (fun p : Config 2 w.k × Config 2 w.m => mass K p.1 p.2 w.polarization)
      (w.x, w.y) := by
  have hdup (n : ℕ) : Continuous (fun x : Config 2 n => Fin.append (timeReflectionN 2 x) x) := by
    have hmir : Continuous (timeReflectionN 2 (n := n)) := by
      refine continuous_pi fun i => continuous_pi fun d => ?_
      by_cases hd : d = 0 <;> simp only [timeReflectionN, timeReflection, hd, ite_true, ite_false] <;>
        fun_prop
    exact (Fin.continuous_append n n).comp (hmir.prodMk continuous_id)
  let A := Fin.append (fun i => transform (Matrix.diagonal Reflection.timeSign) (w.polarization i))
    w.polarization
  have ht := (hc _ _ A).continuousAt ((open_separated _ _).mem_nhds
    (show (Fin.append (timeReflectionN 2 w.x) w.x, Fin.append (timeReflectionN 2 w.y) w.y) ∈
      {p : Config 2 (w.k+w.k) × Config 2 (w.m+w.m) | IsSeparated p.1 p.2} from
      Reflection.mirror_separated w w))
  exact ht.comp (x := (w.x, w.y))
    (((hdup w.k).comp continuous_fst).prodMk ((hdup w.m).comp continuous_snd)).continuousAt

theorem continuous_cost (hc : Primary.Regular K)
    (p : Split S) (q : Split T) (A : Fin k → Tensor)
    (hx : Gap S x a b) (hy : Gap T y a b) (hs : IsSeparated x y) :
    ContinuousAt (fun r : Config 2 k × Config 2 m => cost K p q A a b r.1 r.2) (x,y) := by
  have hl : ContinuousAt (fun r : Config 2 k × Config 2 m =>
      mass K (p.left a r.1) (q.left a r.2) (p.leftTensor A)) (x,y) :=
    (continuous_mass hc (p.lowWord q A hx hy hs)).comp_of_eq
      (((p.left_continuous a).comp continuous_fst).prodMk
        ((q.left_continuous a).comp continuous_snd)).continuousAt rfl
  have hr : ContinuousAt (fun r : Config 2 k × Config 2 m =>
      mass K (p.right b r.1) (q.right b r.2) (p.rightTensor A)) (x,y) :=
    (continuous_mass hc (p.highWord q A hx hy hs)).comp_of_eq
      (((p.right_continuous b).comp continuous_fst).prodMk
        ((q.right_continuous b).comp continuous_snd)).continuousAt rfl
  exact (hl.add hr).div_const 2

theorem Gap.near (h : Gap S x a b) : ∀ᶠ y in 𝓝 x, Gap S y a b := by
  apply Eventually.and
  · refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun _ hh => (hh hi).elim
    exact ((((continuous_apply 0).comp (continuous_apply i)).tendsto x).eventually_lt_const
      (h.1 i hi)).mono fun _ hu _ => hu
  · refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ S
    · exact ((((continuous_apply 0).comp (continuous_apply i)).tendsto x).eventually_const_lt
        (h.2 i hi)).mono fun _ hu _ => hu
    exact Eventually.of_forall fun _ hh => (hi hh).elim

theorem Gap.buffer (h : Gap S x a a) : ∀ᶠ δ in 𝓝 (0 : ℝ), Gap S x a (a+δ) := by
  refine (Eventually.of_forall fun _ => h.1).and (eventually_all.mpr fun i => ?_)
  by_cases hi : i ∈ S
  · have ht : Tendsto (fun δ : ℝ => a + δ) (𝓝 0) (𝓝 a) := by
      simpa using (show Continuous (fun δ : ℝ => a + δ) by fun_prop).tendsto 0
    exact (ht.eventually_lt_const (h.2 i hi)).mono fun _ hu _ => hu
  exact Eventually.of_forall fun _ hh => (hi hh).elim

/-- One common radius and complex bound for all nearby centres. -/
theorem local_time (hm : MovingLimit ν z ℓ K) (he : Rigid K) (hc : Primary.Regular K)
    (A : Fin k → Tensor) (hs : IsSeparated x y) (hx : Gap S x a a) (hy : Gap T y a a) :
    ∃ δ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ᶠ p in 𝓝 (x,y), ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 δ) ∧ (∀ z ∈ ball 0 δ, ‖G z‖ ≤ B) ∧
      ∀ t : ℝ, |t| < δ → G t = (K k m (move S p.1 t) (move T p.2 t) A : ℂ) := by
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hS, hT⟩ := (hpos.and ((hx.buffer.and hy.buffer).filter_mono
    nhdsWithin_le_nhds)).exists
  let e := splitAt S
  let f := splitAt T
  let B := |cost K e f A a (a+δ) x y| + 1
  have hcost := (continuous_cost hc e f A hS hT hs).tendsto.eventually_lt_const
    (show cost K e f A a (a+δ) x y < B from lt_add_of_le_of_pos (le_abs_self _) one_pos)
  have hsep : ∀ᶠ p in 𝓝 (x,y), IsSeparated p.1 p.2 := (open_separated _ _).mem_nhds hs
  refine ⟨δ, hδ, B, by unfold B; positivity, ?_⟩
  filter_upwards [hcost, hsep, (continuous_fst.tendsto (x,y)).eventually hS.near,
    (continuous_snd.tendsto (x,y)).eventually hT.near] with p hp hp' hu hv
  obtain ⟨G, hG, hB, hreal⟩ := gap_extension hm he hc e f A hu hv hp'
  exact ⟨G, hG, fun z hz => (hB z hz).trans hp.le, hreal⟩

end StressTensor.Pointwise
end
