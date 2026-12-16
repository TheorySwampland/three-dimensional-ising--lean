module

public import UniqueCFT.Conformal.Modular.Inclusion.Positive
public import UniqueCFT.Conformal.Pressure.Detector
public import UniqueCFT.Entropy.Pressure.Continuity
public import UniqueCFT.Entropy.Pressure.Envelope

/-!
# The half-sided variation on a moving cut

A single detector chart and one joint vector work for all directions.
The initial cut may have a signed background. The explicit analytic
input is the right-variation formula for these amplified pairs.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} (K : Kinematics G) {f g h w : Profile}

open Classical in
def directionAxis (f : Profile) : TubeAxis H :=
  if hf : Direction f then K.positiveAxis hf.allowed hf.nonneg else K.verticalAxis

theorem directionAxis_real (hf : Direction f) (t : ℝ) (x : H) :
    (directionAxis K f).act t x = K.system.flow f t x := by
  rw [directionAxis, dite_eq_left hf]
  exact K.positiveAxis_real hf.allowed hf.nonneg t x

variable {K}

theorem move_profile (D : CutData K.system) (hf : Direction f) (g : Profile) (t : ℝ) :
    conjugate (K.system.flow f t) (G.net.cut g) = G.net.cut (g+t • f) := by
  obtain ⟨C,hC⟩ := hf.abs_le
  rw [add_comm]
  exact D.transport hf.continuous hC t g

theorem half_profile (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1) (hg : Allowed g)
    (hf : Direction f) :
    HST (G.net.cut g) G.vacuum (K.system.flow f) (directionAxis K f) where
  unit := hΩ
  cyclic := (G.standardCut hg).1
  dual := (G.standardCut hg).2
  fix := (K.system.path hf.allowed).fix
  positive := directionAxis_real K hf
  half t ht := by
    rw [move_profile D hf]
    exact G.net.cut_anti (le_add_of_nonneg_right (hf.scale ht).nonneg)

variable {F : VonNeumannAlgebra H} {n : ℕ} [NeZero n] (e : Chart F n)

def information (G : Ground H) (F : VonNeumannAlgebra H) (w g : Profile) : ℝ :=
  mutualInfo G.vacuum F (G.net.cut (w+g))

def realizations (G : Ground H) (w g : Profile) : Set (Carrier n H) :=
  copies (algebra n (G.net.cut (w+g))) (joint e G.vacuum)

def energy (K : Kinematics G) (n : ℕ) (f : Profile) (ψ : Carrier n H) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * Real.pi) * cost (liftAxis n (directionAxis K f)) ψ

def variationAt (K : Kinematics G) (w : Profile) : Prop :=
  ∀ {g f : Profile}, Direction g → Direction f →
    RightVariation (algebra n (G.net.cut (w+g))) (reference e G.vacuum) (joint e G.vacuum)
      (liftFlow n (K.system.flow f)) (liftAxis n (directionAxis K f))

theorem variation_of_detector (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (hd : e.spectrum.Diagonal G.vacuum) (hw : Allowed w) (hp : Apart (G.net.cut w) F)
    (hv : variationAt e K w) :
    Variation (information G F w) (envelope (realizations e G w) (energy K n)) := by
  have hf : Factor F := ⟨n,NeZero.ne n,⟨e⟩⟩
  have hm {x : Profile} (hx : Direction x) : Apart (G.net.cut (w+x)) F :=
    hp.mono (G.net.cut_anti (le_add_of_nonneg_right hx.nonneg)) le_rfl
  apply variation_of_envelope
  · intro x y hx _ hxy
    exact hf.mutual_mono hΩ (G.net.cut_anti (add_le_add_right hxy w)) (hm hx).symm
  · intro x y hx hy
    have h := half_profile D hΩ (hw.add hx.allowed) hy
    apply (continuousOn_information hΩ hf (hm hx) h.half h.continuous).congr
    intro t _
    simp only [move_profile D hy, information, add_assoc]
  · intro x y hx hy
    have h := half_profile D hΩ (hw.add hx.allowed) hy
    apply (h.detector_limit e hd (hm hx) (hv hx hy)).congr
    intro t
    rw [move_profile D hy, secantRate, information, information, add_assoc]
  · intro x y _ _ hxy
    exact copies_anti _ (algebra_mono n (G.net.cut_anti (add_le_add_right hxy w)))

/-- Right variation on the amplified Hilbert space. Only finite initial
relative entropy enters this analytic statement. -/
def Formula (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] : Prop :=
  ∀ {M : VonNeumannAlgebra E} {Ω ψ : E} {U : Flow (Motion E)} {A : TubeAxis E},
    HST M Ω U A → ‖ψ‖ = 1 →
      MeasureTheory.IntegrableOn (Kosaki.integrand
        (FiniteChain.score M (expect ψ) (expect Ω))) (Set.Ioi 0) →
      RightVariation M Ω ψ U A

theorem variationAt_of_formula (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (hd : e.spectrum.Diagonal G.vacuum) (hw : Allowed w) (hp : Apart (G.net.cut w) F)
    (hv : Formula (Carrier n H)) : variationAt e K w := by
  intro g f hg hf
  have h := half_profile D hΩ (hw.add hg.allowed) hf
  have h' := hp.mono (G.net.cut_anti (le_add_of_nonneg_right hg.nonneg)) le_rfl
  have hi := (h.detector e hd h' (s := 0) le_rfl).1
  rw [Flow.zero, conjugate_one] at hi
  exact hv (h.extend e hd h') (norm_joint e hΩ) hi

theorem variation_of_formula (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (hd : e.spectrum.Diagonal G.vacuum) (hw : Allowed w) (hp : Apart (G.net.cut w) F)
    (hv : Formula (Carrier n H)) :
    Variation (information G F w) (envelope (realizations e G w) (energy K n)) :=
  variation_of_detector e D hΩ hd hw hp (variationAt_of_formula e D hΩ hd hw hp hv)

end UniqueCFT.Entropy.Pressure
end
