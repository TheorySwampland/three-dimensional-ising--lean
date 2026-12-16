module

public import UniqueCFT.Entropy.Pulse.ThinWindow
import Mathlib.Tactic.Positivity

/-! One sequence of radii handles all fixed openings. The numerical
bounds may depend on the width and need only tend to zero, even when
the contact derivative at zero is not known to be finite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Isolated PulseWord.Algebra Sweep Set Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {L m : ℝ} {U : VonNeumannAlgebra H}
    {ι : Type*} {l : Filter ι} {e : ι → ℝ} {X Y : ι → VonNeumannAlgebra H}

def ThinRange (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ {L m : ℝ}, 0 < m → 2*m < L →
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
      ∀ n : ℕ, ∀ e : ℝ, 0 < e → e < 4^n*R → 2*(4^n*R)*e < m^2 →
        chargeAt Ω (M (above 0)).commutant (M (capWindow (2*(4^n*R)) L)).commutant
          (M (shallowWindow L m e)) ≤ ENNReal.ofReal (c n)

theorem ThinControl.range (h : ThinControl Ω M) : ThinRange Ω M := by
  obtain ⟨R,g,hw⟩ := h
  refine ⟨R,(hw one_pos (show (2:ℝ)*1 < 3 by norm_num)).radius,?_⟩
  intro L m hm hl
  exact ⟨_,tendsto_seriesCost (hw hm hl).sum,(hw hm hl).bound⟩

theorem ThinRange.uniform (h : ThinRange Ω M) (v : Vacuum Ω) (hp : PlanarLocal M)
    (hm : 0 < m) (hl : 2*m < L) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ X Y, X ≤ M (shallowWindow L m e) → Y ≤ M (outerWindow L m e) →
      chargeAt Ω (M (above 0)).commutant (join (M (above 0)).commutant X) Y < δ := by
  obtain ⟨R,hr,hw⟩ := h
  obtain ⟨c,hc,hb⟩ := hw hm hl
  have he := ENNReal.tendsto_ofReal hc
  rw [ENNReal.ofReal_zero] at he
  obtain ⟨n,hn⟩ := (he.eventually_lt_const hδ).exists
  have hR : 0 < (4:ℝ)^n * R := by positivity
  have hM := div_pos (sq_pos_of_pos hm) (mul_pos two_pos hR)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hM)] with e h₀ h₁ h₂
  intro X Y hX hY
  have hx := (lt_div_iff₀' (mul_pos two_pos hR)).mp h₂
  exact (open_pair_le v hp hm h₀ h₁ hx hX hY).trans_lt ((hb n e h₀ h₁ hx).trans_lt hn)

theorem ThinRange.tendsto (h : ThinRange Ω M) (v : Vacuum Ω) (hp : PlanarLocal M)
    (hm : 0 < m) (hl : 2*m < L) (he : Tendsto e l (𝓝[>] (0:ℝ)))
    (hX : ∀ᶠ n in l, X n ≤ M (shallowWindow L m (e n)))
    (hY : ∀ᶠ n in l, Y n ≤ M (outerWindow L m (e n))) :
    Tendsto (fun n => chargeAt Ω (M (above 0)).commutant
      (join (M (above 0)).commutant (X n)) (Y n)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge zero_le h).elim,?_⟩
  intro δ hδ
  filter_upwards [hX,hY,he.eventually (h.uniform v hp hm hl hδ)] with i hx hy hi
  exact hi _ _ hx hy

theorem ThinRange.tendsto_motion (h : ThinRange Ω M)
    (v : Vacuum Ω) (hp : PlanarLocal M) (hm : 0 < m) (hl : 2*m < L)
    (he : Tendsto e l (𝓝[>] (0:ℝ)))
    (u : ι → Motion H) (hv : ∀ i, u i Ω = Ω)
    (hu : ∀ i, conjugate (u i) (M (above 0)).commutant = U)
    (hX : ∀ᶠ i in l, X i ≤ conjugate (u i) (M (shallowWindow L m (e i))))
    (hY : ∀ᶠ i in l, Y i ≤ conjugate (u i) (M (outerWindow L m (e i)))) :
    Tendsto (fun i => chargeAt Ω U (join U (X i)) (Y i)) l (𝓝 0) := by
  have h₁ := hX.mono fun i hi =>
    (conjugate_mono (u i)⁻¹ hi).trans_eq (conjugate_inv _ _)
  have h₂ := hY.mono fun i hi =>
    (conjugate_mono (u i)⁻¹ hi).trans_eq (conjugate_inv _ _)
  refine (h.tendsto v hp hm hl he h₁ h₂).congr' (Eventually.of_forall ?_)
  intro i
  have hc (A : VonNeumannAlgebra H) : conjugate (u i) (conjugate (u i)⁻¹ A) = A := by
    rw [← conjugate_mul,mul_inv_cancel,conjugate_one]
  rw [← chargeAt_fixed (u i) v.unit (hv i),conjugate_join,hu,hc,hc]

end UniqueCFT.Entropy.Pulse
end
