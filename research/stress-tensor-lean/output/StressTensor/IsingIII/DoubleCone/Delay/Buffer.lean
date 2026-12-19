module

public import StressTensor.IsingIII.DoubleCone.Delay.Path

/-! A single positive height preserves all strict cone margins on
the compact support, even as distinct real coordinates approach one another. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Delay

open Matrix Filter Set QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open UniqueCFT.Diamond (time)
open UniqueCFT.Diamond.Domain (vertical vertical_im)
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Tube
open ComplexChart
open scoped Topology ContDiff

variable {n : ℕ} {K : Set (Point 2)} {c : Fin n → ℝ}

def direction (x : Point 2) (u a : ℝ) := a • velocity x (u * a)

theorem direction_zero {x : Point 2} (hx : x ∈ cone) (a : ℝ) :
    direction x 0 a = a • D x := by
  rw [direction, zero_mul, velocity_zero hx]

theorem direction_continuous {x : Point 2} (hx : x ∈ cone) (a : ℝ) :
    ContinuousAt (fun p : ℝ × Point 2 => direction p.2 p.1 a) (0,x) :=
  (continuousAt_const (y := a)).smul ((velocity_continuous hx (0*a)).comp
    (f := fun p : ℝ × Point 2 => (p.2,p.1*a)) (x := (0,x)) (by fun_prop))

/-- A common positive height interval for all slots, including the first. -/
structure Safe (K : Set (Point 2)) (c : Fin n → ℝ) (b : ℝ) : Prop where
  heights : Ordered K c
  initial : ∀ u ∈ Icc 0 b, ∀ i, ∀ x ∈ K,
    direction x u (c i) - (4 : ℝ) • time ∈ openFutureCone 2
  gap : ∀ u ∈ Icc 0 b, ∀ {i j}, i < j → ∀ x ∈ K, ∀ y ∈ K,
    direction y u (c j) - direction x u (c i) - (4 : ℝ) • time ∈ openFutureCone 2

theorem Ordered.safe (ho : Ordered K c) (hc : IsCompact K) (hk : K ⊆ cone) :
    ∃ b : ℝ, 0 < b ∧ Safe K c b := by
  have hi : ∀ᶠ u : ℝ in 𝓝 0, ∀ i, ∀ x ∈ K,
      direction x u (c i) - (4 : ℝ) • time ∈ openFutureCone 2 := by
    refine eventually_all.mpr fun i => hc.eventually_forall_of_forall_eventually ?_
    intro x hx
    apply ((direction_continuous (hk hx) (c i)).sub continuousAt_const)
    apply UniqueCFT.Diamond.Future.isOpen_cone.mem_nhds
    simpa only [Pi.sub_apply, direction_zero (hk hx), time] using ho.initial i x hx
  have hg : ∀ᶠ u : ℝ in 𝓝 0, ∀ i j, i < j → ∀ p ∈ K ×ˢ K,
      direction p.2 u (c j) - direction p.1 u (c i) - (4 : ℝ) • time ∈ openFutureCone 2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i < j
    · apply (show ∀ᶠ u : ℝ in 𝓝 0, ∀ p ∈ K ×ˢ K,
        direction p.2 u (c j) - direction p.1 u (c i) - (4 : ℝ) • time ∈ openFutureCone 2 from
        (hc.prod hc).eventually_forall_of_forall_eventually ?_).mono
      · exact fun _ hu _ => hu
      intro p hp
      have hd : ContinuousAt (fun z : ℝ × Point 2 × Point 2 =>
          direction z.2.2 z.1 (c j) - direction z.2.1 z.1 (c i) - (4 : ℝ) • time) (0,p) :=
        (((direction_continuous (hk hp.2) (c j)).comp
          (f := fun z : ℝ × Point 2 × Point 2 => (z.1,z.2.2)) (x := (0,p)) (by fun_prop)).sub
          ((direction_continuous (hk hp.1) (c i)).comp
          (f := fun z : ℝ × Point 2 × Point 2 => (z.1,z.2.1)) (x := (0,p)) (by fun_prop))).sub
          continuousAt_const
      apply hd
      apply UniqueCFT.Diamond.Future.isOpen_cone.mem_nhds
      simpa only [direction_zero (hk hp.1), direction_zero (hk hp.2), time] using
        ho.ordered hij p.1 hp.1 p.2 hp.2
    exact Eventually.of_forall fun _ h => (hij h).elim
  obtain ⟨b, hb, hl⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (hi.and hg))
  exact ⟨b, hb, ho, fun _ hu => (hl hu).1,
    fun _ hu {_ _} hij x hx y hy => (hl hu).2 _ _ hij (x,y) ⟨hx,hy⟩⟩

theorem Safe.mono {a b : ℝ} (h : Safe K c b) (hab : a ≤ b) : Safe K c a :=
  ⟨h.heights, fun u hu => h.initial u ⟨hu.1, hu.2.trans hab⟩,
    fun u hu => @h.gap u ⟨hu.1, hu.2.trans hab⟩⟩

#check @direction_zero
#print axioms direction_zero
#check @direction_continuous
#print axioms direction_continuous
#check @Ordered.safe
#print axioms Ordered.safe
#check @Safe.mono
#print axioms Safe.mono

end StressTensor.IsingIII.DoubleCone.Delay
end
