module

public import StressTensor.IsingIII.RealTime.Word.Orbit
public import StressTensor.IsingIII.RealTime.Word.Real
public import StressTensor.IsingIII.RealTime.Kernel.Mixed
public import StressTensor.IsingIII.RealTime.Pinch.Slot
public import StressTensor.IsingIII.RealTime.Oscillation.Field.Actual

/-! Position integrals of the actual mixed kernel and their joint
Wightman edge. The real positions, imaginary times and Schwartz tests
may converge along the same arbitrary filter. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Word

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} {n : ℕ}

open MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place)

section Position

variable {s t K : Fin n → ℝ} {a : Config 2 n} {z : ComplexConfig 2 n} {q : Tube.PointC}

/-- The last gap is arbitrary, so its imaginary time can be set to zero. -/
def verticalGaps (s t : Fin n → ℝ) (i : Fin n) : Tube.PointC :=
  if hi : i.val+1 < n then Kernel.delay (t i + s ⟨i.val+1,hi⟩) else 0

theorem verticalGaps_eq (s t : Fin n → ℝ) (i : Fin n) (hi : i.val+1 < n) :
    verticalGaps s t i = Tube.timeAxis (vertical (t i + s ⟨i.val+1,hi⟩)) := by
  rw [verticalGaps, dite_eq_left hi, Kernel.delay]

theorem verticalGaps_closed (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (i : Fin n) :
    verticalGaps s t i ∈ Tube.closed := by
  unfold verticalGaps
  split
  · exact Kernel.delay_closed (add_pos (ht i) (hs _)).le
  · exact Tube.closed_zero

theorem gaps_after_closed (hq : q ∈ Tube.closed) (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hg : Kernel.Gaps a s t z) (i : Fin n) : Tube.after q z i ∈ Tube.closed := by
  unfold Tube.after
  split
  · rename_i hi
    exact Tube.region_closed (hg.ordered hs ht i hi)
  · exact hq

/-- Add a real spacetime increment at each insertion. -/
def displace (z : ComplexConfig 2 n) (x : Config 2 n) : ComplexConfig 2 n :=
  fun i => z i + Tube.realPoint (x i)

theorem gaps_displace (hg : Kernel.Gaps a s t z) (x : Config 2 n) :
    Kernel.Gaps (x+a) s t (displace z x) := by
  intro i hi
  simp only [displace, add_sub_add_comm, hg i hi, Pi.add_apply]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Tube.realPoint, Complex.ofReal_sub, Complex.ofReal_add]
  ring

theorem translated_weight (f : Fin n → 𝓢(Point 2, ℂ)) (a x : Config 2 n) :
    weight (fun i => (f i).compSubConstCLM ℂ (a i)) (x+a) = weight f x := by
  simp only [weight, Pi.add_apply, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]

variable (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))

theorem ordered_positions (hP : ∀ i, (P i).Spatial) (hq : q ∈ Tube.closed)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hg : Kernel.Gaps a s t z) :
    scalar P f (Tube.after q z) = ⟪GNS.vacuum R,
      Pinch.ordered P (fun i => (f i).compSubConstCLM ℂ (a i)) hs ht (GNS.vacuum R)⟫_ℂ := by
  have he (i : Fin n) (hi : i.val+1 < n) :
      Tube.after q z i = Tube.realPoint (a ⟨i.val+1,hi⟩ - a i) + verticalGaps s t i := by
    rw [Tube.after, dite_eq_left hi, verticalGaps_eq s t i hi]
    exact hg i hi
  rw [translate_scalar P f a hP (gaps_after_closed hq hs ht hg) (verticalGaps_closed hs ht) he]
  exact ordered P _ hs ht (verticalGaps_closed hs ht) (verticalGaps_eq s t)

theorem integrable_positions (a : Config 2 n)
    {A : Fin n → Place → GNS.space R →L[ℂ] GNS.space R}
    (ha : ∀ i x, Continuous (fun y => A i y x)) (hb : ∀ i y, ‖A i y‖ ≤ K i)
    (x y : GNS.space R) :
    Integrable (fun p => weight f p * ⟪x, factors (fun i => orbitOp (A i)) (p+a) y⟫_ℂ) := by
  have hc := continuous_factors (fun i => orbitOp (A i))
    (fun i => Pinch.orbit_continuous (ha i) (hb i)) y
  have hi : Continuous (fun p => ⟪x, factors (fun i => orbitOp (A i)) (p+a) y⟫_ℂ) :=
    continuous_const.inner (hc.comp (continuous_id.add continuous_const))
  refine ((integrable_weight f).norm.mul_const (‖x‖ * ((∏ i, K i) * ‖y‖))).mono'
    ((continuous_weight f).mul hi).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (factors_bound (fun i => orbitOp (A i))
      (K := K) (fun i => (norm_nonneg _).trans (hb i 0))
      (fun i => Pinch.orbit_bound (hb i)) (p+a) y) (norm_nonneg x))) (norm_nonneg _)

theorem positions_integral {A : Fin n → Place → GNS.space R →L[ℂ] GNS.space R}
    (hP : ∀ i, (P i).Spatial) (hq : q ∈ Tube.closed)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hg : Kernel.Gaps a s t z)
    (he : ∀ i, (P i).Compression (s i) (t i) (A i))
    (ha : ∀ i x, Continuous (fun y => A i y x)) (hb : ∀ i y, ‖A i y‖ ≤ K i) :
    scalar P f (Tube.after q z) = ∫ x, weight f x *
      ⟪GNS.vacuum R, factors (fun i => orbitOp (A i)) (x+a) (GNS.vacuum R)⟫_ℂ := by
  rw [ordered_positions P f hP hq hs ht hg, ordered_integral P _ hs ht he ha hb,
    ← integral_add_right_eq_self _ a]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [translated_weight]

end Position

/-- A real configuration with a separate imaginary time at each letter. -/
def lift (a : Config 2 n) (d : Fin n → ℝ) : ComplexConfig 2 n :=
  fun i => Tube.realPoint (a i) + Kernel.delay (d i)

theorem displace_lift (a x : Config 2 n) (d : Fin n → ℝ) :
    displace (lift a d) x = lift (a+x) d := by
  funext i k
  simp only [displace, lift, Tube.realPoint, Pi.add_apply, Complex.ofReal_add]
  ring

theorem lift_gaps (a : Config 2 n) {d : Fin n → ℝ} (hd : StrictMono d) :
    ∃ s t : Fin n → ℝ, (∀ i, 0 < s i) ∧ (∀ i, 0 < t i) ∧
      Kernel.Gaps a s t (lift a d) := by
  let s : Fin n → ℝ := fun i => if 0 < i.val then
    (d i - d ⟨i.val-1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) / 2 else 1
  let t : Fin n → ℝ := fun i => if hi : i.val+1 < n then
    (d ⟨i.val+1, hi⟩ - d i) / 2 else 1
  refine ⟨s, t, ?_, ?_, ?_⟩
  · intro i
    unfold s
    split
    · exact half_pos (sub_pos.mpr (hd (show (⟨i.val-1, by omega⟩ : Fin n) < i from
        show i.val - 1 < i.val by omega)))
    · exact one_pos
  · intro i
    unfold t
    split
    · exact half_pos (sub_pos.mpr (hd (show i < (⟨i.val+1, by omega⟩ : Fin n) from
        Nat.lt_succ_self _)))
    · exact one_pos
  intro i hi
  have hsum : t i + s ⟨i.val+1, hi⟩ = d ⟨i.val+1, hi⟩ - d i := by
    simp [s, t, hi, add_halves]
  unfold lift
  rw [add_sub_add_comm, ← Tube.realPoint_sub, ← Kernel.delay_sub, hsum]

theorem tendsto_lift {ι : Type*} {l : Filter ι} {b : ι → Config 2 n} {a : Config 2 n}
    {d : ι → Fin n → ℝ} (ha : Tendsto b l (𝓝 a)) (hd : Tendsto d l (𝓝 0)) :
    Tendsto (fun r => lift (b r) (d r)) l (𝓝 (fun i => Tube.realPoint (a i))) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hx : Tendsto (fun r => Tube.realPoint (b r i)) l (𝓝 (Tube.realPoint (a i))) :=
    tendsto_pi_nhds.mpr fun k => Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ha i) k)
  have ht := (Kernel.delay_continuous.tendsto 0).comp (tendsto_pi_nhds.mp hd i)
  simpa only [Function.comp_def, Kernel.delay_zero, add_zero, lift] using hx.add ht

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ : ℝ} {mesh : ℕ → ℝ} {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest}
    {ha : IsVanishingMesh mesh} (M : Unit.Model μ R p) (D : Source h p ha)
    {k m : ℕ} (i j : Fin k → Fin 3)

theorem slot_spatial (u : Fin k ⊕ Fin m) : (Pinch.matrix M D i j u).Spatial := by
  cases u with
  | inl v => exact D.spatial M (i v) (j v)
  | inr _ => exact Chain.magneticMatrix_spatial h ha M

theorem slot_data (u : Fin k ⊕ Fin m) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (Pinch.matrix M D i j u).Compression s t (fun y => Kernel.slot D M i j u y hs ht) ∧
    (∀ x, Continuous (fun y => Kernel.slot D M i j u y hs ht x)) ∧
    ∃ C : ℝ, ∀ y, ‖Kernel.slot D M i j u y hs ht‖ ≤ C := by
  cases u with
  | inl v =>
    exact ⟨D.compression M (i v) (j v) hs ht, D.gap_continuous M (i v) (j v) hs ht,
      _, fun y => D.gap_bound M y (i v) (j v) hs ht⟩
  | inr _ =>
    exact ⟨Chain.magnetic_compression h ha M hs ht, Chain.magnetic_continuous h ha M hs ht,
      _, fun y => Chain.magnetic_bound h ha M y hs ht⟩

variable (e : Fin n ≃ Fin k ⊕ Fin m) (f : Fin n → 𝓢(Point 2, ℂ))
    {a : Config 2 n} {s t : Fin n → ℝ} {v : ComplexConfig 2 n}

theorem mixed_position {q : Tube.PointC} (hq : q ∈ Tube.closed)
    (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u) (hg : Kernel.Gaps a s t v) :
    Integrable (fun x => weight f x * Kernel.mixed D M i j e (displace v x)) ∧
    scalar (fun u => Pinch.matrix M D i j (e u)) f (Tube.after q v) =
      ∫ x, weight f x * Kernel.mixed D M i j e (displace v x) := by
  let A (u : Fin n) (y : Place) := Kernel.slot D M i j (e u) y (hs u) (ht u)
  have hA (u : Fin n) := slot_data M D i j (e u) (hs u) (ht u)
  choose K hK using fun u => (hA u).2.2
  have he : (fun x => weight f x * Kernel.mixed D M i j e (displace v x)) =
      fun x => weight f x *
        ⟪GNS.vacuum R, factors (fun u => orbitOp (A u)) (x+a) (GNS.vacuum R)⟫_ℂ := by
    funext x
    exact congrArg (fun c => weight f x * c)
      (Kernel.mixed_real D M i j e (x+a) hs ht (gaps_displace hg x))
  rw [he]
  exact ⟨integrable_positions f a (A := A) (K := K) (fun u => (hA u).2.1) hK _ _,
    positions_integral (fun u => Pinch.matrix M D i j (e u)) f (A := A) (K := K)
      (fun u => slot_spatial M D i j (e u))
      hq hs ht hg (fun u => (hA u).1) (fun u => (hA u).2.1) hK⟩

theorem mixed_integral (hs : ∀ u, 0 < s u) (ht : ∀ u, 0 < t u) (hg : Kernel.Gaps a s t v) :
    scalar (fun u => Pinch.matrix M D i j (e u)) f (Tube.after 0 v) =
      ∫ x : Config 2 n, (∏ u, f u (x u)) *
        Kernel.mixed D M i j e (fun u => v u + Tube.realPoint (x u)) :=
  (mixed_position M D i j e f Tube.closed_zero hs ht hg).2

theorem lift_integral (a : Config 2 n) {d : Fin n → ℝ} (hd : StrictMono d) :
    scalar (fun u => Pinch.matrix M D i j (e u)) f (Tube.after 0 (lift a d)) =
      ∫ x, weight f x * Kernel.mixed D M i j e (lift (a+x) d) := by
  obtain ⟨s, t, hs, ht, hg⟩ := lift_gaps a hd
  simpa only [displace_lift] using (mixed_position M D i j e f Tube.closed_zero hs ht hg).2

/-- No fixed ray is required. The points, their imaginary times and the
tests may approach their edge data simultaneously. -/
theorem mixed_boundary {ι : Type*} {l : Filter ι} {b : ι → Config 2 n} {d : ι → Fin n → ℝ}
    {g : ι → Fin n → 𝓢(Point 2, ℂ)} (hb : Tendsto b l (𝓝 a)) (hd : Tendsto d l (𝓝 0))
    (hm : ∀ᶠ r in l, StrictMono (d r)) (hf : Tendsto g l (𝓝 f)) :
    Tendsto (fun r => ∫ x, weight (g r) x * Kernel.mixed D M i j e (lift (b r + x) (d r))) l
      (𝓝 ⟪GNS.vacuum R, product (fun u => Pinch.matrix M D i j (e u))
        (fun u => (f u).compSubConstCLM ℂ (a u))⟫_ℂ) := by
  let P := fun u => Pinch.matrix M D i j (e u)
  have hc : ∀ᶠ r in l, ∀ u, Tube.after 0 (lift (b r) (d r)) u ∈ Tube.closed := by
    filter_upwards [hm] with r hr
    obtain ⟨s, t, hs, ht, hg⟩ := lift_gaps (b r) hr
    exact gaps_after_closed Tube.closed_zero hs ht hg
  have hv := joint_scalar P (Tube.after_real_closed Tube.closed_zero a) hf
    (Tube.tendsto_after 0 (tendsto_lift hb hd)) hc
  rw [real_after P f a (fun u => slot_spatial M D i j (e u)) Tube.closed_zero] at hv
  exact hv.congr' (hm.mono fun r hr => lift_integral M D i j e (g r) (b r) hr)

end StressTensor.IsingIII.RealTime.Word
end
