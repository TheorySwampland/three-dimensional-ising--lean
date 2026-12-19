module

public import StressTensor.IsingIII.RealTime.Candidate.Basic
public import UniqueCFT.Conformal.Tube.Velocity
public import UniqueCFT.Conformal.Tube.RealBoundary
public import OSReconstruction.Wightman.Reconstruction.WickRotation.ForwardTubeLorentz
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Distributional identities for a single tensor. The weak equations are
tested on products of compact real letters. Holomorphic uniqueness and
integration by parts transport them to the whole tube. The list of slots
varied by translating the tensor is a singleton in absolute coordinates
and the full list in the relative chart. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Candidate

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WickRotationReconstruction
open Filter Matrix UniqueCFT.Radial
open scoped Topology

open QFTInfra.WightmanAxiom MeasureTheory
open QFTModel.Ising3D (RealTest)
open UniqueCFT.Tube (Boundary boundary_sum testDeriv cbasis tubePartial
  isOpen_tube zero_of_real_tensors)

variable {n : ℕ} {ι : Type} [Fintype ι] {slot : ι → Fin n}

abbrev Distribution (n : ℕ) := Fin 3 → Fin 3 → Test 2 n → ℂ

/-- A product of real compactly supported scalar tests. -/
def CompactProduct (u : Test 2 n) : Prop :=
  ∃ f : Fin n → RealTest, (∀ k, HasCompactSupport (f k : Point 2 → ℝ)) ∧
    ∀ x, u x = ∏ k, (f k (x k) : ℂ)

/-- One real covariant tensor and the scalar insertions. The Lorentz
matrix acts on the points, so tests transform by its inverse. -/
structure BoundaryLaw (W : Word n) (w : Distribution n) (slot : ι → Fin n) : Prop where
  data : ∀ i j, Boundary (W i j) (w i j)
  symmetric : ∀ u, CompactProduct u → ∀ i j, w i j u = w j i u
  trace : ∀ u, CompactProduct u → ∑ i, metric ℂ 2 i i * w i i u = 0
  divergence : ∀ u, CompactProduct u → ∀ j,
    ∑ i, metric ℂ 2 i i * ∑ k, w i j (testDeriv (slot k) i u) = 0
  lorentz : ∀ L, IsProperOrthochronous L → ∀ u v : Test 2 n, CompactProduct u →
    (∀ x, v x = u (fun k => metricAdjoint L *ᵥ x k)) →
    ∀ a c, w a c u = ∑ r, ∑ s, (liftMatrix L r a * liftMatrix L s c) * w r s v

variable {F G : ComplexConfig 2 n → ℂ} {f g : Test 2 n → ℂ}

theorem boundary_zero (h : Boundary F f) (he : ∀ u, CompactProduct u → f u = 0) :
    ∀ z ∈ forwardTube 2 n, F z = 0 := by
  apply zero_of_real_tensors h.holo
  intro φ hφ η hη
  let ψ (k : Fin n) : SchwartzMap (Point 2) ℂ := SchwartzMap.postcompCLM Complex.ofRealCLM (φ k)
  have hc (k) : HasCompactSupport (ψ k : Point 2 → ℂ) :=
    (hφ k).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  obtain ⟨u, hu, huc⟩ := IsingI.exists_compact_tensor ψ hc
  have hx : ∀ x, u x = ∏ k, (φ k (x k) : ℂ) := hu
  have ht := h.limit u huc η hη
  rw [he u ⟨φ, hφ, hx⟩] at ht
  simpa only [hx] using ht

theorem boundary_eq (h : Boundary F f) (k : Boundary G g)
    (he : ∀ u, CompactProduct u → f u = g u) :
    ∀ z ∈ forwardTube 2 n, F z = G z := by
  have hz := boundary_zero (h.add (k.const_mul (-1))) (by
    intro u hu
    rw [he u hu, neg_one_mul, add_neg_cancel])
  simpa only [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] using hz

/-- Conversion to the connected Lorentz group used by the tube lemmas. -/
def properMatrix (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) :
    LorentzGroup 2 := ⟨L, hL.1.1, hL.1.2, hL.2⟩

theorem properMatrix_inverse (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) :
    (properMatrix L hL)⁻¹.val = metricAdjoint L := rfl

theorem act_mem (Λ : LorentzGroup 2) {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    act (liftMatrix Λ.val) z ∈ forwardTube 2 n := by
  rw [IsingI.forwardTube_eq] at hz ⊢
  exact restricted_preserves_forward_tube Λ z hz

theorem act_approach (L : Matrix (Fin 3) (Fin 3) ℝ) (x η : Config 2 n) (ε : ℝ) :
    act (liftMatrix L) (approach x η ε) =
      approach (fun k => L *ᵥ x k) (fun k => L *ᵥ η k) ε := by
  funext k i
  simp only [act, liftMatrix, approach, mulVec, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem act_direction (Λ : LorentzGroup 2) {η : Config 2 n} (hη : ForwardDirection η) :
    ForwardDirection (fun k => Λ.val *ᵥ η k) := by
  have hh := act_mem Λ (IsingI.approach_mem_forwardTube hη one_pos 0)
  rw [act_approach] at hh
  simpa only [forwardTube, Set.mem_ofPred_eq, approach, Complex.add_im, Complex.ofReal_im,
    Complex.ofReal_one, one_mul, Complex.mul_I_im, Complex.ofReal_re, zero_add] using hh

theorem act_differentiable (L : Matrix (Fin 3) (Fin 3) ℂ) :
    Differentiable ℂ (act (n := n) L) := by
  intro z
  refine differentiableAt_pi.mpr fun k => differentiableAt_pi.mpr fun r => ?_
  change DifferentiableAt ℂ (fun u : ComplexConfig 2 n => ∑ a, L r a * u k a) z
  refine DifferentiableAt.fun_sum fun a _ => ?_
  exact (differentiableAt_pi.mp (differentiableAt_pi.mp
    (differentiableAt_id (𝕜 := ℂ) (x := z)) k) a).const_mul _

/-- Pulling back the holomorphic function by a real Lorentz matrix
pushes the compact test through the inverse, with unit Jacobian. -/
theorem lorentz_boundary (h : Boundary F f) (Λ : LorentzGroup 2) :
    Boundary (fun z => F (act (liftMatrix Λ.val) z)) (fun u => f (lorentzCompSchwartz Λ u)) := by
  refine ⟨h.holo.comp (act_differentiable _).differentiableOn (fun _ hz => act_mem Λ hz),
    fun u hu η hη => ?_⟩
  have hc : HasCompactSupport (lorentzCompSchwartz Λ u : Config 2 n → ℂ) :=
    hu.comp_homeomorph
      (ContinuousLinearEquiv.piCongrRight (fun _ : Fin n => lorentzInvCLEquiv Λ)).toHomeomorph
  refine (h.limit _ hc _ (act_direction Λ hη)).congr' ?_
  refine Eventually.of_forall fun ε => ?_
  refine (integral_lorentz_eq_self Λ (fun x : Config 2 n =>
    F (approach x (fun k => Λ.val *ᵥ η k) ε) * lorentzCompSchwartz Λ u x)).symm.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [act_approach]
  exact congrArg (_ * ·) (lorentzCompSchwartz_comp_lorentz Λ u x)

variable {W : Word n} {w : Distribution n} {z : ComplexConfig 2 n}

theorem BoundaryLaw.tube_symmetric (h : BoundaryLaw W w slot) (hz : z ∈ forwardTube 2 n)
    (i j : Fin 3) : W i j z = W j i z :=
  boundary_eq (h.data i j) (h.data j i) (fun u hu => h.symmetric u hu i j) z hz

theorem BoundaryLaw.tube_trace (h : BoundaryLaw W w slot) (hz : z ∈ forwardTube 2 n) :
    ∑ i, metric ℂ 2 i i * W i i z = 0 :=
  boundary_zero (boundary_sum fun i : Fin 3 => (h.data i i).const_mul (metric ℂ 2 i i))
    h.trace z hz

theorem BoundaryLaw.tube_divergence (h : BoundaryLaw W w slot) (hz : z ∈ forwardTube 2 n)
    (j : Fin 3) :
    ∑ i, metric ℂ 2 i i * fderiv ℂ (W i j) z (∑ k, cbasis (slot k) i) = 0 := by
  have hb := boundary_sum fun i : Fin 3 =>
    (boundary_sum fun k : ι => (h.data i j).differentiate (slot k) i).const_mul (metric ℂ 2 i i)
  have hx := boundary_zero hb (by
    intro u hu
    simp only [Finset.sum_neg_distrib, mul_neg, h.divergence u hu j, neg_zero]) z hz
  simpa only [tubePartial, map_sum] using hx

theorem BoundaryLaw.tube_lorentz (h : BoundaryLaw W w slot) (hz : z ∈ forwardTube 2 n)
    (L : Matrix (Fin 3) (Fin 3) ℝ) (hL : IsProperOrthochronous L) (a c : Fin 3) :
    W a c z = ∑ r, ∑ s, (liftMatrix L r a * liftMatrix L s c) *
      W r s (act (liftMatrix L) z) := by
  let Λ := properMatrix L hL
  have hb := boundary_sum fun r : Fin 3 => boundary_sum fun s : Fin 3 =>
    (lorentz_boundary (h.data r s) Λ).const_mul (liftMatrix L r a * liftMatrix L s c)
  refine boundary_eq (h.data a c) hb ?_ z hz
  intro u hu
  exact h.lorentz L hL u (lorentzCompSchwartz Λ u) hu
    (fun x => lorentzCompSchwartz_apply Λ u x) a c

theorem velocity_sum (i : Fin 3) : (∑ k : Fin n, cbasis k i) = velocity i := by
  funext k
  rw [Finset.sum_apply]
  simp [cbasis, Pi.single_apply, velocity]

/-- Direct application to the relative-coordinate distribution. -/
theorem BoundaryLaw.relative (h : BoundaryLaw W w id) : TubeLaw W where
  holo i j := (h.data i j).holo
  symmetric _ hz := h.tube_symmetric hz
  trace _ hz := h.tube_trace hz
  divergence _ hz j := by simpa only [id_eq, velocity_sum] using h.tube_divergence hz j
  lorentz _ hz := h.tube_lorentz hz

/-- A common translation tested on real compact products, as in the
translation part of the Wightman covariance axiom. -/
def Translates (w : Distribution n) : Prop :=
  ∀ a : Point 2, ∀ u v : Test 2 n, CompactProduct u →
    (∀ x, v x = u (fun k => x k + a)) → ∀ i j, w i j u = w i j v

abbrev Event := Fin 3 → ℂ

def embed (a : Point 2) : Event := fun i => a i

def move (z : ComplexConfig 2 n) (a : Event) : ComplexConfig 2 n := fun k => z k + a

theorem move_real_mem (hz : z ∈ forwardTube 2 n) (a : Point 2) :
    move z (embed a) ∈ forwardTube 2 n := by
  change ForwardDirection (fun k i => (move z (embed a) k i).im)
  simp only [move, embed, Pi.add_apply, Complex.add_im, Complex.ofReal_im, add_zero]
  exact hz

theorem translate_boundary (h : Boundary F f) (a : Point 2) :
    Boundary (fun z => F (move z (embed a)))
      (fun u => f (u.compSubConstCLM ℝ (fun _ => a))) := by
  let d : Config 2 n := fun _ => a
  have hd : Differentiable ℂ (fun z : ComplexConfig 2 n => move z (embed a)) :=
    differentiable_id.add (differentiable_const (c := fun _ : Fin n => embed a))
  refine ⟨h.holo.comp hd.differentiableOn (fun _ hz => move_real_mem hz a),
    fun u hu η hη => ?_⟩
  have hc : HasCompactSupport (u.compSubConstCLM ℝ d : Config 2 n → ℂ) :=
    hu.comp_homeomorph (Homeomorph.subRight d)
  refine (h.limit _ hc η hη).congr' ?_
  refine Eventually.of_forall fun ε => ?_
  dsimp only
  rw [← integral_add_right_eq_self _ d]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have he : approach (x + d) η ε = move (approach x η ε) (embed a) := by
    funext k i
    simp only [d, move, embed, approach, Pi.add_apply, Complex.ofReal_add]
    ring
  dsimp only
  rw [he, SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right]

theorem BoundaryLaw.real_shift (h : BoundaryLaw W w slot) (ht : Translates w)
    (hz : z ∈ forwardTube 2 n) (a : Point 2) (i j : Fin 3) :
    W i j (move z (embed a)) = W i j z := by
  refine boundary_eq (translate_boundary (h.data i j) a) (h.data i j) ?_ z hz
  intro u hu
  exact (ht (-a) u (u.compSubConstCLM ℝ (fun _ => a)) hu (fun x => by
    rw [SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
    rfl) i j).symm

theorem convex_tube (n : ℕ) : Convex ℝ (forwardTube 2 n) := by
  let P : ComplexConfig 2 n →ₗ[ℝ] Config 2 n :=
    { toFun := fun z k i => (z k i).im
      map_add' := by intro x y; funext k i; simp
      map_smul' := by intro r x; funext k i; simp [Complex.real_smul] }
  rw [IsingI.forwardTube_eq, forwardTube_eq_imPreimage]
  exact (forwardConeAbs_convex 2 n).linear_preimage P

/-- Continue a real translation along the complex line through the
imaginary displacement. Convexity supplies one connected parameter domain. -/
theorem BoundaryLaw.imaginary_shift (h : BoundaryLaw W w slot) (ht : Translates w)
    (hz : z ∈ forwardTube 2 n) (a : Point 2)
    (ha : move z (Complex.I • embed a) ∈ forwardTube 2 n) (i j : Fin 3) :
    W i j (move z (Complex.I • embed a)) = W i j z := by
  let v : ComplexConfig 2 n := fun _ => embed a
  let line (p : ℂ) := z + p • v
  let U := line ⁻¹' forwardTube 2 n
  have hd : Differentiable ℂ line := by unfold line; fun_prop
  have ho : IsOpen U := (isOpen_tube n).preimage hd.continuous
  have h₀ : (0 : ℂ) ∈ U := by simpa [U, line] using hz
  have hc : Convex ℝ U := by
    intro p hp q hq r s hr hs hrs
    have he : r • line p + s • line q = line (r • p + s • q) := by
      unfold line
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul,
        add_smul, smul_assoc, smul_assoc]
    change line _ ∈ forwardTube 2 n
    rw [← he]
    exact convex_tube n hp hq hr hs hrs
  have hw : AnalyticOnNhd ℂ (fun p => W i j (line p)) U := by
    intro p hp
    exact ((h.data i j).holo.comp hd.differentiableOn
      (show Set.MapsTo line U (forwardTube 2 n) from fun _ hq => hq)).analyticAt (ho.mem_nhds hp)
  have hl : Tendsto Complex.ofReal (𝓝[≠] 0) (𝓝[≠] 0) := by
    have hu : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto (0 : ℝ)
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hu.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht' using Complex.ofReal_ne_zero.mpr ht'
  have he : ∃ᶠ p in 𝓝[≠] (0 : ℂ), W i j (line p) = W i j z := by
    apply hl.frequently
    refine Frequently.of_forall fun t => ?_
    have hx : line t = move z (embed (t • a)) := by
      funext k r
      simp [line, v, move, embed]
    rw [hx, h.real_shift ht hz]
  exact hw.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
    hc.isPreconnected h₀ he (show Complex.I ∈ U from ha)

theorem BoundaryLaw.shift (h : BoundaryLaw W w slot) (ht : Translates w)
    (hz : z ∈ forwardTube 2 n) (a : Event) (ha : move z a ∈ forwardTube 2 n)
    (i j : Fin 3) : W i j (move z a) = W i j z := by
  let u : Point 2 := fun r => (a r).re
  let v : Point 2 := fun r => (a r).im
  have he : move z a = move (move z (embed u)) (Complex.I • embed v) := by
    funext k r
    simp only [move, embed, u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [he] at ha ⊢
  rw [h.imaginary_shift ht (move_real_mem hz u) v ha, h.real_shift ht hz]

#check @StressTensor.IsingIII.RealTime.Candidate.Distribution
#check @StressTensor.IsingIII.RealTime.Candidate.CompactProduct
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw
#check @StressTensor.IsingIII.RealTime.Candidate.boundary_zero
#check @StressTensor.IsingIII.RealTime.Candidate.boundary_eq
#check @StressTensor.IsingIII.RealTime.Candidate.properMatrix
#check @StressTensor.IsingIII.RealTime.Candidate.properMatrix_inverse
#check @StressTensor.IsingIII.RealTime.Candidate.act_mem
#check @StressTensor.IsingIII.RealTime.Candidate.act_approach
#check @StressTensor.IsingIII.RealTime.Candidate.act_direction
#check @StressTensor.IsingIII.RealTime.Candidate.act_differentiable
#check @StressTensor.IsingIII.RealTime.Candidate.lorentz_boundary
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_symmetric
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_trace
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_divergence
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_lorentz
#check @StressTensor.IsingIII.RealTime.Candidate.velocity_sum
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.relative
#check @StressTensor.IsingIII.RealTime.Candidate.Translates
#check @StressTensor.IsingIII.RealTime.Candidate.Event
#check @StressTensor.IsingIII.RealTime.Candidate.embed
#check @StressTensor.IsingIII.RealTime.Candidate.move
#check @StressTensor.IsingIII.RealTime.Candidate.move_real_mem
#check @StressTensor.IsingIII.RealTime.Candidate.translate_boundary
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.real_shift
#check @StressTensor.IsingIII.RealTime.Candidate.convex_tube
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.imaginary_shift
#check @StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.shift

#print axioms StressTensor.IsingIII.RealTime.Candidate.Distribution
#print axioms StressTensor.IsingIII.RealTime.Candidate.CompactProduct
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw
#print axioms StressTensor.IsingIII.RealTime.Candidate.boundary_zero
#print axioms StressTensor.IsingIII.RealTime.Candidate.boundary_eq
#print axioms StressTensor.IsingIII.RealTime.Candidate.properMatrix
#print axioms StressTensor.IsingIII.RealTime.Candidate.properMatrix_inverse
#print axioms StressTensor.IsingIII.RealTime.Candidate.act_mem
#print axioms StressTensor.IsingIII.RealTime.Candidate.act_approach
#print axioms StressTensor.IsingIII.RealTime.Candidate.act_direction
#print axioms StressTensor.IsingIII.RealTime.Candidate.act_differentiable
#print axioms StressTensor.IsingIII.RealTime.Candidate.lorentz_boundary
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_symmetric
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_trace
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_divergence
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.tube_lorentz
#print axioms StressTensor.IsingIII.RealTime.Candidate.velocity_sum
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.relative
#print axioms StressTensor.IsingIII.RealTime.Candidate.Translates
#print axioms StressTensor.IsingIII.RealTime.Candidate.Event
#print axioms StressTensor.IsingIII.RealTime.Candidate.embed
#print axioms StressTensor.IsingIII.RealTime.Candidate.move
#print axioms StressTensor.IsingIII.RealTime.Candidate.move_real_mem
#print axioms StressTensor.IsingIII.RealTime.Candidate.translate_boundary
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.real_shift
#print axioms StressTensor.IsingIII.RealTime.Candidate.convex_tube
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.imaginary_shift
#print axioms StressTensor.IsingIII.RealTime.Candidate.BoundaryLaw.shift

end StressTensor.IsingIII.RealTime.Candidate
end
