module

public import StressTensor.IsingIII.RealTime.Tube.Graph
public import UniqueCFT.Conformal.Spectrum.Regular

/-! Interior tube evolution is holomorphic in every shifted-energy graph.
A fixed positive heat step provides a local bounded factor for each
order, independently of the input vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable (R : WightmanFamily 2) {z w : PointC} {a b : Point 2} {t : ℝ} {u : ℂ}

variable {x y : GNS.space R}

theorem power_add (hx : SmoothVector (GNS.timeGroup R Diamond.time) x)
    (hy : SmoothVector (GNS.timeGroup R Diamond.time) y) (k : ℕ) :
    power R k (x+y) = power R k x + power R k y := by
  unfold power
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := (Edge.energy_add (Band.power_smooth hx k).mem (Band.power_smooth hy k).mem).2
    unfold Edge.H Edge.clock at he
    simp only [Function.iterate_succ_apply', ih, Band.shift, he]
    abel

theorem power_smul (hx : SmoothVector (GNS.timeGroup R Diamond.time) x) (c : ℂ) (k : ℕ) :
    power R k (c • x) = c • power R k x := by
  unfold power
  induction k with
  | zero => rfl
  | succ k ih =>
    have he := (Edge.energy_smul c (Band.power_smooth hx k).mem).2
    unfold Edge.H Edge.clock at he
    simp only [Function.iterate_succ_apply', ih, Band.shift, he, smul_add]

/-- The order-k graph coordinate of a translated vector, as a bounded
operator at interior displacements. -/
def regular (k : ℕ) (z : PointC) : GNS.space R →L[ℂ] GNS.space R := by
  classical
  exact if hz : z ∈ region then
    LinearMap.mkContinuous
      { toFun := fun x => power R k (Z R z x)
        map_add' := fun x y => by
          rw [map_add, power_add R (smooth_interior R hz x) (smooth_interior R hz y)]
        map_smul' := fun c x => by
          rw [map_smul, RingHom.id_apply, power_smul R (smooth_interior R hz x)] }
      ((1 + ((k : ℝ)+1) / (margin hz).choose)^k)
      (power_bound R (margin hz).choose_spec.1 (region_closed (margin hz).choose_spec.2) k)
  else 0

theorem regular_apply (hz : z ∈ region) (k : ℕ) (x : GNS.space R) :
    regular R k z x = power R k (Z R z x) := by
  rw [regular, dite_eq_left hz]
  rfl

theorem regular_bound (ht : 0 < t) (hz : z - timeAxis (vertical t) ∈ closed) (k : ℕ) :
    ‖regular R k z‖ ≤ (1 + ((k : ℝ)+1)/t)^k := by
  have hi := region_add (heat_region ht) hz
  rw [add_sub_cancel] at hi
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [regular_apply R hi]
  exact power_bound R ht hz k x

theorem regular_factor (ht : 0 < t) (hz : z - timeAxis (vertical t) ∈ closed) (k : ℕ) :
    regular R k z = (regular R k (timeAxis (vertical t))).comp
      (Z R (z - timeAxis (vertical t))) := by
  have hi := region_add (heat_region ht) hz
  rw [add_sub_cancel] at hi
  ext x
  rw [regular_apply R hi, ContinuousLinearMap.comp_apply, regular_apply R (heat_region ht),
    Z_heat R ht.le, Z_factor R ht.le hz]

theorem differentiableAt_regular (hz : z ∈ region) (k : ℕ) :
    DifferentiableAt ℂ (regular R k) z := by
  obtain ⟨δ, hd, hs⟩ := margin hz
  let q := timeAxis (vertical δ)
  have hf : DifferentiableAt ℂ (fun w => w - q) z :=
    (differentiable_id (𝕜 := ℂ) z).sub_const q
  have hm := (differentiableAt_Z R hs).comp z hf
  refine ((differentiableAt_const (𝕜 := ℂ) (x := z) (regular R k q)).clm_comp hm
    ).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.preimage_mem_nhds (region_open.mem_nhds hs)] with w hw
  exact regular_factor R hd (z := w) (region_closed hw) k

theorem differentiable_regular (k : ℕ) : DifferentiableOn ℂ (regular R k) region :=
  fun _ hz => (differentiableAt_regular R hz k).differentiableWithinAt

theorem differentiable_power_moving (k : ℕ) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {s : Set D} {f : D → PointC} {v : D → GNS.space R}
    (hf : DifferentiableOn ℂ f s) (hm : MapsTo f s region) (hv : DifferentiableOn ℂ v s) :
    DifferentiableOn ℂ (fun z => power R k (Z R (f z) (v z))) s := by
  refine (((differentiable_regular R k).comp hf hm).clm_apply hv).congr fun z hz => ?_
  exact (regular_apply R (hm hz) k _).symm

theorem differentiable_power (k : ℕ) (x : GNS.space R) :
    DifferentiableOn ℂ (fun z => power R k (Z R z x)) region :=
  ((differentiable_regular R k).clm_apply (differentiableOn_const x)).congr
    fun _ hz => (regular_apply R hz k x).symm

end StressTensor.IsingIII.RealTime.Tube
end
