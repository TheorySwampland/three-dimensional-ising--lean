module

public import StressTensor.IsingIII.RealTime.Chain.Product

/-! A Euclidean word in increasing time order. Its noncommutative
operator product retains both arbitrary endpoint vectors. The empty
word corresponds to the identity at its single plane. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {η : FieldLaw} {n : ℕ}

/-- Pointwise product on the full sample space, with a fixed association. -/
def bundle : {n : ℕ} → (Fin n → Ambient η) → Ambient η
  | 0, _ => Lp.const 2 η.toMeasure 1
  | _+1, f => Joint.Probe.packet (μ := η) (f 0) (bundle fun i => f i.succ)

variable {f : Fin n → Ambient η} (hf : ∀ i, Joint.Capped (μ := η) (f i))

theorem bundle_cap (hf : ∀ i, Joint.Capped (μ := η) (f i)) :
    Joint.Capped (μ := η) (bundle (η := η) f) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [bundle]
    filter_upwards [Lp.coeFn_const 2 η.toMeasure (1 : ℝ)] with ω h
    simp only [h, Function.const_apply, abs_one, le_refl]
  | succ n ih =>
    rw [bundle]
    exact packet_cap (hf 0) (ih (f := fun i => f i.succ) fun i => hf i.succ)

include hf in
theorem bundle_ae : bundle (η := η) f =ᵐ[η.toMeasure] fun ω => ∏ i, f i ω := by
  induction n with
  | zero =>
    simp only [bundle, Finset.univ_eq_empty, Finset.prod_empty]
    exact Lp.coeFn_const 2 η.toMeasure (1 : ℝ)
  | succ n ih =>
    rw [bundle]
    refine (Joint.Probe.packet_ae (hf 0) _).trans ?_
    filter_upwards [ih (f := fun i => f i.succ) fun i => hf i.succ] with ω h
    rw [h, Fin.prod_univ_succ (fun i => f i ω)]

include hf in
theorem bundle_local {U : Set (Point 2)} (hl : ∀ i, f i ∈ localSpace η U) :
    bundle (η := η) f ∈ localSpace η U := by
  induction n with
  | zero =>
    rw [bundle]
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 η.toMeasure (1 : ℝ)).symm)
  | succ n ih =>
    rw [bundle]
    exact Joint.Probe.packet_local (hf 0) (hl 0)
      (ih (f := fun i => f i.succ) (fun i => hf i.succ) (fun i => hl i.succ))

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))

theorem segment_one (s : ℝ) (h₁ : Joint.Capped (μ := Probe.law μ p)
    (Lp.const 2 (Probe.law μ p).toMeasure 1)) : segment M hμ h₁ s s = 1 := by
  have he (Y : Bulk (Probe.law μ p)) : multiplier h₁ Y = Y := by
    apply Lp.ext
    filter_upwards [multiplier_ae h₁ Y, Lp.coeFn_const 2 (Probe.law μ p).toMeasure (1 : ℝ)]
      with ω h h'
    rw [h, h', Function.const_apply, Complex.ofReal_one, one_mul]
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [segment_inner, he, LinearIsometry.inner_map_map]
  rfl

def word {F : Fin n → Ambient (Probe.law μ p)} (hf : ∀ i, Joint.Capped (μ := Probe.law μ p) (F i))
    (b : Fin (n+1) → ℝ) : GNS.space R →L[ℂ] GNS.space R :=
  (List.ofFn fun i => segment M hμ (hf i) (b i.castSucc) (b i.succ)).prod

variable {F : Fin n → Ambient (Probe.law μ p)} {b : Fin (n+1) → ℝ}

theorem word_eq (hf : ∀ i, Joint.Capped (μ := Probe.law μ p) (F i)) (hb : Monotone b)
    (hl : ∀ i, F i ∈ localSpace (Probe.law μ p) (above (b i.castSucc)))
    (hr : ∀ i, F i ∈ localSpace (Probe.law μ p) (below (b i.succ))) :
    word M hμ hf b = segment M hμ (bundle_cap hf) (b 0) (b (Fin.last n)) := by
  induction n with
  | zero =>
    rw [word, List.ofFn_zero, List.prod_nil, Fin.last_zero]
    exact (segment_one M hμ _ (bundle_cap hf)).symm
  | succ n ih =>
    let G : Fin n → Ambient (Probe.law μ p) := fun i => F i.succ
    have hg : ∀ i, Joint.Capped (μ := Probe.law μ p) (G i) := fun i => hf i.succ
    let c : Fin (n+1) → ℝ := fun i => b i.succ
    have hc : Monotone c := hb.comp Fin.strictMono_succ.monotone
    have hgl (i : Fin n) : G i ∈ localSpace (Probe.law μ p) (above (c i.castSucc)) :=
      hl i.succ
    have hgr (i : Fin n) : G i ∈ localSpace (Probe.law μ p) (below (c i.succ)) :=
      hr i.succ
    have hright : bundle (η := Probe.law μ p) G ∈ localSpace (Probe.law μ p) (above (c 0)) := by
      refine bundle_local hg fun i => localSpace_mono _ ?_ (hgl i)
      exact fun _ h => lt_of_le_of_lt (hc (Fin.zero_le _)) h
    rw [word, List.ofFn_succ, List.prod_cons]
    change segment M hμ (hf 0) (b 0) (c 0) * word M hμ hg c = _
    rw [ih hg hc hgl hgr]
    exact segment_mul M hμ (hf 0) (bundle_cap hg) (hb (Fin.zero_le _))
      (hc (Fin.zero_le (Fin.last n))) (hr 0) hright

theorem word_vacuum (hf : ∀ i, Joint.Capped (μ := Probe.law μ p) (F i)) (hb : Monotone b)
    (hl : ∀ i, F i ∈ localSpace (Probe.law μ p) (above (b i.castSucc)))
    (hr : ∀ i, F i ∈ localSpace (Probe.law μ p) (below (b i.succ))) :
    ⟪GNS.vacuum R, word M hμ hf b (GNS.vacuum R)⟫_ℂ =
      ((∫ ω, ∏ i, F i ω ∂(Probe.law μ p).toMeasure : ℝ) : ℂ) := by
  rw [word_eq M hμ hf hb hl hr, segment_vacuum, integral_congr_ae (bundle_ae hf)]

end StressTensor.IsingIII.RealTime.Chain
end
