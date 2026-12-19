module

public import StressTensor.IsingIII.DoubleCone.Delay.Frame
public import StressTensor.IsingIII.DoubleCone.Boundary.Limit

/-! The curved and vertical smeared values have the same limit in
the double-cone chart, for any finite number of insertion points. -/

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

open Boundary (Param Regular box)
variable {X : Config 2 n} {S : Set (Config 2 n)} {b : ℝ}
open MeasureTheory
open Boundary (Amplitude Lift Varies interiorBox)
variable {F : ComplexConfig 2 n → ℂ} {A : Input n → ℂ}

def cube (K : Set (Point 2)) (n : ℕ) : Set (Config 2 n) := {X | ∀ i, X i ∈ K}

theorem compact_cube (hK : IsCompact K) (n : ℕ) : IsCompact (cube K n) := by
  simpa only [cube, Set.pi, Set.mem_univ, forall_true_left] using
    (isCompact_univ_pi (ι := Fin n) (fun _ => hK))

/-- In a correlation against a fixed positive-time vector we also keep
the first imaginary displacement inside the open future cone. -/
def forwardTube (n : ℕ) : Set (ComplexConfig 2 n) :=
  {z | z ∈ Kernel.ordered n ∧ ∀ i, z i ∈ region}

theorem forward_open (n : ℕ) : IsOpen (forwardTube n) := by
  have hi : IsOpen {z : ComplexConfig 2 n | ∀ i, z i ∈ region} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => region_open.preimage (continuous_apply i)
  exact (Kernel.ordered_open n).inter hi

theorem Margin.forward {z : ComplexConfig 2 n} {e : ℝ} (hz : Margin z e) (he : 0 < e) :
    z ∈ forwardTube n := ⟨hz.fits.ordered he, hz.positive he⟩

structure TubeBound (F : ComplexConfig 2 n → ℂ) : Prop where
  smooth : ∀ z ∈ forwardTube n, ContDiffAt ℂ 1 F z
  bound : ∃ δ : ℝ, 0 < δ ∧ ∃ (C : ℝ) (N : ℕ), ∀ e ∈ Ioc 0 δ,
    ∀ z : ComplexConfig 2 n, Margin z e → e ^ N * ‖F z‖ ≤ C

theorem stage_amplitude (hS : IsCompact S)
    (hA : ∀ p : Input n, p.2 ∈ S → ContDiffAt ℝ ∞ A p)
    (hs : ∀ p : Input n, p.2 ∉ S → A p = 0) (b : ℝ) :
    ∃ T : Amplitude S b, Varies T Boundary.slide Prod.fst ∧
      ∀ p, T.val p = A (stage p) := by
  let T : Amplitude S b :=
    ⟨A ∘ stage,
      fun p hp => (hA (stage p) hp.2.2).comp p (f := stage) smooth_stage.contDiffAt,
      fun p hp => hs (stage p) hp⟩
  have hu (y : Input n) (hy : y.2 ∉ S) : A =ᶠ[𝓝 y] 0 := by
    filter_upwards [(hS.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hy]
      with p hp using hs p hp
  let B : Amplitude S b := {
    val := fun p => fderiv ℝ A (stage p) (1,0)
    smooth := by
      intro p hp
      exact (((hA (stage p) hp.2.2).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := ((1,0) : Input n)))).comp p (f := stage) smooth_stage.contDiffAt
    support := by
      intro p hp
      rw [(hu (stage p) hp).fderiv_eq]
      simp }
  refine ⟨T, ⟨B, ?_⟩, fun _ => rfl⟩
  intro p hp
  change fderiv ℝ (A ∘ stage) p Boundary.slide =
    (p.1 : ℂ) * fderiv ℝ A (stage p) (1,0)
  rw [fderiv_comp p ((hA (stage p) hp.2.2).differentiableAt (by simp))
    (smooth_stage.differentiable (by simp) p), ContinuousLinearMap.comp_apply,
    stage_slide, map_smul, Complex.real_smul]

theorem TubeBound.growth (hF : TubeBound F) (ho : Ordered K c)
    (hK : IsCompact K) (hk : K ⊆ cone) :
    ∃ a : ℝ, 0 < a ∧ Safe K c (a ^ 2) ∧
      (∀ p ∈ box (cube K n) (a ^ 2), (Boundary.frame (sweep c) p).det ≠ 0) ∧
      ∃ N, Boundary.Growth (sweep c) F (cube K n) (a ^ 2) N := by
  have ht (X : Config 2 n) (hX : X ∈ cube K n) : ∀ i, X i ∈ cone := fun i => hk (hX i)
  obtain ⟨δ,hδ,C,N,hC⟩ := hF.bound
  obtain ⟨b,hb,hs⟩ := ho.safe hK hk
  obtain ⟨u,hu,hi⟩ := Boundary.exists_frame_box (compact_cube hK n)
    (regular_sweep c ht 0) (frame_base_ne c ht)
  have hr : 0 < min δ (min b u) := lt_min hδ (lt_min hb hu)
  refine ⟨Real.sqrt _, Real.sqrt_pos.mpr hr, ?_⟩
  rw [Real.sq_sqrt hr.le]
  have h₁ := min_le_left δ (min b u)
  have h₂ := (min_le_right δ (min b u)).trans (min_le_left b u)
  have h₃ := (min_le_right δ (min b u)).trans (min_le_right b u)
  refine ⟨hs.mono h₂, fun p hp => hi p ⟨⟨hp.1.1,hp.1.2.trans h₃⟩,hp.2⟩, N, C, ?_⟩
  intro p hp
  exact hC p.1 ⟨hp.1.1, hp.1.2.trans h₁⟩ _ ((hs.mono h₂).sweep_margin hp.1 hp.2.1 hp.2.2)

/-- A smooth factor may vary with the imaginary displacement. The
limit uses its value at height zero and the real image coordinates. -/
theorem TubeBound.change (hF : TubeBound F) (ho : Ordered K c)
    (hK : IsCompact K) (hk : K ⊆ cone)
    (hA : ∀ p : Input n, p.2 ∈ cube K n → ContDiffAt ℝ ∞ A p)
    (hs : ∀ p : Input n, p.2 ∉ cube K n → A p = 0) {l : ℂ}
    (hv : Tendsto (fun e => ∫ X, F (verticalPoints c e (g ∘ X)) * A (0,X))
      (𝓝[>] (0 : ℝ)) (𝓝 l)) :
    Tendsto (fun e => ∫ X, F (gC ∘ verticalPoints c e X) * A (e,X))
      (𝓝[>] (0 : ℝ)) (𝓝 l) := by
  have ht (X : Config 2 n) (hX : X ∈ cube K n) : ∀ i, X i ∈ cone := fun i => hk (hX i)
  obtain ⟨a,ha,hc,hi,N,hg⟩ := hF.growth ho hK hk
  obtain ⟨T, hT, hE⟩ := stage_amplitude (compact_cube hK n) hA hs (a ^ 2)
  have hZ := regular_sweep c ht (a ^ 2)
  have hf : ∀ p ∈ interiorBox (cube K n) (a ^ 2), ContDiffAt ℂ 1 F (sweep c p) :=
    fun _ hp => hF.smooth _ ((hc.sweep_margin hp.1 hp.2.1 hp.2.2).forward hp.1.1)
  have lim := Boundary.boundary_limit ha (compact_cube hK n) hZ hf hg
    (Boundary.lift_radial_of_frame hZ hi) (lift_slide ht hi) hT (l := l)
  simpa only [Boundary.pairing, sweep_zero, sweep_one, hE, stage, mul_zero, mul_one] using
    lim (by simpa only [Boundary.pairing, sweep_zero, hE, stage, mul_zero] using hv)

#check @compact_cube
#print axioms compact_cube
#check @forward_open
#print axioms forward_open
#check @Margin.forward
#print axioms Margin.forward
#check @stage_amplitude
#print axioms stage_amplitude
#check @TubeBound.growth
#print axioms TubeBound.growth
#check @TubeBound.change
#print axioms TubeBound.change

end StressTensor.IsingIII.DoubleCone.Delay
end
