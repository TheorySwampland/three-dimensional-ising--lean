module

public import StressTensor.IsingIII.RealTime.Tube.Holomorphic
public import StressTensor.IsingIII.RealTime.Band.Core

/-! Boundary values of the forward tube as strong limits. Adding a single
positive heat step gives interior continuity, and the contraction bound
allows its uniform removal over the entire closed tube. The same argument
applies after every power of the shifted time generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Tube

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

variable (R : WightmanFamily 2) {z w : PointC} {a b : Point 2} {t : ℝ} {u : ℂ}

/-- The actual energy graph coordinates of the original reconstructed field. -/
abbrev power (k : ℕ) (x : GNS.space R) :=
  (Band.shift (GNS.timeGroup R Diamond.time))^[k] x

variable {x y : GNS.space R}

theorem smooth_Z (hz : z ∈ closed) (hx : SmoothVector (GNS.timeGroup R Diamond.time) x) :
    SmoothVector (GNS.timeGroup R Diamond.time) (Z R z x) := by
  unfold SmoothVector
  simp_rw [← Z_preserves R hz _ _]
  exact ((Z R z).restrictScalars ℝ).contDiff.comp hx

theorem power_Z (hz : z ∈ closed) (hx : SmoothVector (GNS.timeGroup R Diamond.time) x) (k : ℕ) :
    power R k (Z R z x) = Z R z (power R k x) := by
  unfold power
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Band.shift,
      ((Z_preserves R hz).preserves_energy (Band.power_smooth hx k).mem).2, Band.shift, map_add]

theorem norm_power_Z (hz : z ∈ closed) (hx : SmoothVector (GNS.timeGroup R Diamond.time) x)
    (k : ℕ) : ‖power R k (Z R z x)‖ ≤ ‖power R k x‖ := by
  rw [power_Z R hz hx]
  exact norm_Z R hz _

theorem Z_factor (ht : 0 ≤ t) (hz : z - timeAxis (vertical t) ∈ closed) (x : GNS.space R) :
    Z R z x = (timeHeat R).T t (Z R (z - timeAxis (vertical t)) x) := by
  rw [← Z_heat R ht, ← Z_add R (heat_closed ht) hz, add_sub_cancel]

theorem smooth_interior (hz : z ∈ region) (x : GNS.space R) :
    SmoothVector (GNS.timeGroup R Diamond.time) (Z R z x) := by
  obtain ⟨δ, hd, hs⟩ := margin hz
  rw [Z_factor R hd.le (region_closed hs)]
  exact smooth_heat (positiveSpectrum R Diamond.time time_future) hd _

theorem power_bound (ht : 0 < t) (hz : z - timeAxis (vertical t) ∈ closed)
    (k : ℕ) (x : GNS.space R) :
    ‖power R k (Z R z x)‖ ≤ (1 + ((k : ℝ)+1) / t)^k * ‖x‖ := by
  rw [Z_factor R ht.le hz]
  exact (Band.heat_power_bound (positiveSpectrum R Diamond.time time_future) ht k _).trans
    (mul_le_mul_of_nonneg_left (norm_Z R hz x) (by positivity))

theorem proj_Z (hz : z ∈ closed) (n : ℕ) (x : GNS.space R) :
    Band.proj (GNS.timeGroup R Diamond.time) n (Z R z x) =
      Z R z (Band.proj (GNS.timeGroup R Diamond.time) n x) :=
  Band.proj_commute (Z_preserves R hz) n x

theorem proj_damping (ht : 0 ≤ t) (hz : z - timeAxis (vertical t) ∈ closed)
    (n : ℕ) (x : GNS.space R) :
    ‖Band.proj (GNS.timeGroup R Diamond.time) n (Z R z x)‖ ≤
      Real.exp (-(n : ℝ)*t) * ‖Band.proj (GNS.timeGroup R Diamond.time) n x‖ := by
  have hm := closed_add hz (heat_closed ht)
  rw [sub_add_cancel] at hm
  rw [proj_Z R hm, Z_factor R ht hz, ← Z_commute_heat R hz ht]
  exact (norm_Z R hz _).trans
    (Band.norm_heat_proj (positiveSpectrum R Diamond.time time_future) n ht x)

theorem shifted_continuous (ht : 0 < t) (x : GNS.space R) :
    ContinuousOn (fun z => Z R z ((timeHeat R).T t x)) closed := by
  let q := timeAxis (vertical t)
  have hc : Continuous (fun z : PointC => z + q) := continuous_id.add continuous_const
  refine ((differentiable_apply R x).continuousOn.comp hc.continuousOn ?_).congr ?_
  · intro w hw
    change w + q ∈ region
    rw [add_comm]
    exact region_add (heat_region ht) hw
  intro w hw
  simp only [Function.comp_apply, q, Z_add R hw (heat_closed ht.le), Z_heat R ht.le]

/-- At a null displacement or a real boundary point continuity is strong. -/
theorem continuous_apply (x : GNS.space R) : ContinuousOn (fun z => Z R z x) closed := by
  have hu : TendstoUniformlyOn (fun t z => Z R z ((timeHeat R).T t x))
      (fun z => Z R z x) (𝓝[>] 0) closed := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendsto_nhds.mp (timeHeat_tendsto R x) ε hε] with t ht
    intro w hw
    rw [dist_comm, dist_eq_norm, ← map_sub]
    exact (norm_Z R hw _).trans_lt (by rwa [← dist_eq_norm])
  exact hu.continuousOn (eventually_mem_nhdsWithin.mono fun _ ht =>
    shifted_continuous R ht x).frequently

theorem continuous_power (hx : SmoothVector (GNS.timeGroup R Diamond.time) x) (k : ℕ) :
    ContinuousOn (fun z => power R k (Z R z x)) closed :=
  (continuous_apply R (power R k x)).congr (fun _ hz => power_Z R hz hx k)

theorem graph_edge (hx : SmoothVector (GNS.timeGroup R Diamond.time) x) (k : ℕ)
    (a : Point 2) :
    Tendsto (fun z => power R k (Z R z x)) (𝓝[closed] (realPoint a))
      (𝓝 (power R k (GNS.translation R a x))) := by
  rw [← Z_real]
  exact (continuous_power R hx k _ (real_closed a)).tendsto

theorem heat_edge (hx : SmoothVector (GNS.timeGroup R Diamond.time) x) (k : ℕ) :
    Tendsto (fun t => power R k (Z R (timeAxis (vertical t)) x)) (𝓝[>] 0)
      (𝓝 (power R k x)) := by
  refine (Band.heat_power_tendsto (positiveSpectrum R Diamond.time time_future) hx k).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact congrArg (power R k) (Z_heat R hh.le x).symm

variable {ι : Type*} {l : Filter ι} {f : ι → PointC} {v : ι → GNS.space R}

/-- Strong convergence with both the displacement and input vector moving. -/
theorem tendsto_apply (hz : z ∈ closed) (hf : Tendsto f l (𝓝 z))
    (hc : ∀ᶠ i in l, f i ∈ closed) (hv : Tendsto v l (𝓝 x)) :
    Tendsto (fun i => Z R (f i) (v i)) l (𝓝 (Z R z x)) := by
  have h₁ := (continuous_apply R x z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hf, hc⟩)
  have h₂ : Tendsto (fun i => Z R (f i) (v i-x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hc.mono fun i hi => norm_Z R hi _) (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  simpa only [Function.comp_def, map_sub, sub_add_cancel, zero_add] using h₂.add h₁

theorem tendsto_power_apply (hz : z ∈ closed) (hf : Tendsto f l (𝓝 z))
    (hc : ∀ᶠ i in l, f i ∈ closed) (hx : SmoothVector (GNS.timeGroup R Diamond.time) x)
    (hs : ∀ᶠ i in l, SmoothVector (GNS.timeGroup R Diamond.time) (v i)) (k : ℕ)
    (hv : Tendsto (fun i => power R k (v i)) l (𝓝 (power R k x))) :
    Tendsto (fun i => power R k (Z R (f i) (v i))) l (𝓝 (power R k (Z R z x))) := by
  rw [power_Z R hz hx]
  refine (tendsto_apply R hz hf hc hv).congr' ?_
  filter_upwards [hc, hs] with i hi hi'
  exact (power_Z R hi hi' k).symm

theorem graph_distance (hz : z ∈ closed) (hf : Tendsto f l (𝓝 z))
    (hc : ∀ᶠ i in l, f i ∈ closed) (hx : SmoothVector (GNS.timeGroup R Diamond.time) x)
    (hs : ∀ᶠ i in l, SmoothVector (GNS.timeGroup R Diamond.time) (v i)) (k : ℕ)
    (hv : Tendsto (fun i => power R k (v i)) l (𝓝 (power R k x))) :
    Tendsto (fun i => ‖power R k (Z R (f i) (v i) - Z R z x)‖) l (𝓝 0) := by
  refine (tendsto_iff_norm_sub_tendsto_zero.mp
    (tendsto_power_apply R hz hf hc hx hs k hv)).congr' ?_
  filter_upwards [hc, hs] with i hi hi'
  exact congrArg norm (Band.power_sub (smooth_Z R hi hi') (smooth_Z R hz hx) k).symm

end StressTensor.IsingIII.RealTime.Tube
end
