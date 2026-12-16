module

public import UniqueCFT.Entropy.Pulse.ThinSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Two separated openings approaching the null plane

Select a sufficiently large fixed radius first. Every pair of sufficiently
shallow openings then has small price. The second opening can occupy both
outer components, and neither opening has to be separated from the
supporting plane by a collar.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Isolated PulseWord.Algebra Sweep Set Filter
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {L m R e : ℝ}
    {X Y : VonNeumannAlgebra H} {g : ℝ → ℝ}

def outerWindow (L m e : ℝ) : Set ℂ :=
  {z | (z.re ≤ -m ∨ L+m ≤ z.re) ∧ 0 < z.im ∧ z.im < e}

theorem shallow_bounded (hm : 0 < m) (L e : ℝ) :
    Bornology.IsBounded (shallowWindow L m e) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨L+e,fun z hz => ?_⟩
  apply (Complex.norm_le_abs_re_add_abs_im z).trans
  rw [abs_of_pos (hm.trans hz.1),abs_of_pos hz.2.2.1]
  linarith only [hm,hz.2.1,hz.2.2.2]

theorem outer_disjoint (hm : 0 < m) (hr : 0 < R) (hx : 2*R*e < m^2) (L : ℝ) :
    Disjoint (outerWindow L m e) (capWindow (2*R) L) := by
  rw [disjoint_left]
  intro z hz h
  have hs := width_lt hm hr hx hz.2.1 hz.2.2
  rcases hz.1 with hl | hl
  · linarith only [hl,h.2.2.1,hs]
  · linarith only [hl,h.2.2.2,hs]

/-- The bound on the full shallow window controls arbitrary subalgebras
on both sides. The approximated side is the shallow window itself. -/
theorem open_pair_le (v : Vacuum Ω) (hp : PlanarLocal M)
    (hm : 0 < m) (he : 0 < e) (hr : e < R) (hx : 2*R*e < m^2)
    (hX : X ≤ M (shallowWindow L m e)) (hY : Y ≤ M (outerWindow L m e)) :
    chargeAt Ω (M (above 0)).commutant (join (M (above 0)).commutant X) Y ≤
      chargeAt Ω (M (above 0)).commutant (M (capWindow (2*R) L)).commutant
        (M (shallowWindow L m e)) := by
  let U := (M (above 0)).commutant
  let A := M (capWindow (2*R) L)
  let E := M (shallowWindow L m e)
  have hu : U ≤ A.commutant := anti (hp.isotone fun _ hz => hz.1)
  have hy : Apart Y A := (hp.locality (outer_disjoint hm (he.trans hr) hx L)).mono hY le_rfl
  have hv : Apart U Y := anti (hY.trans (hp.isotone fun _ hz => hz.2.1))
  have ha : E ≤ A := hp.isotone (shallow_inside hm hr)
  have hs : Apart A.commutant E := anti ha
  have ht := hs.mono hu le_rfl
  have hw := hy.symm.mono ha le_rfl
  have hE := hp.matrix _ (open_shallowWindow L m e) (shallow_bounded hm L e)
  calc
    _ ≤ chargeAt Ω U (join U E) Y :=
      chargeAt_le_of_interval v.unit le_rfl (join_mono le_rfl hX) hv (hv.join_left hw)
    _ ≤ chargeAt Ω U (join U Y) E :=
      FiniteChain.info_le v.finite v.unit (adjoins Ω) hE ht.symm hw hv
    _ ≤ _ := chargeAt_le_of_interval v.unit le_rfl (join_le.mpr ⟨hu,hy⟩) ht hs

/-- A fixed aperture width and clearance use the same sequence of
radii for every sufficiently small depth. -/
structure WindowSeries (Ω : H) (M : Set ℂ → VonNeumannAlgebra H)
    (L m R : ℝ) (g : ℝ → ℝ) : Prop where
  radius : 0 < R
  margin : 0 < m
  length : 2*m < L
  sum : Summable (Isolated.stepCost R L g)
  bound : ∀ n : ℕ, ∀ e : ℝ, 0 < e → e < 4^n*R → 2*(4^n*R)*e < m^2 →
    chargeAt Ω (M (above 0)).commutant (M (capWindow (2*(4^n*R)) L)).commutant
      (M (shallowWindow L m e)) ≤ ENNReal.ofReal (seriesCost (4^n*R) L g)

namespace WindowSeries

variable (d : WindowSeries Ω M L m R g)

include d in
theorem uniform (v : Vacuum Ω) (hp : PlanarLocal M) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ X Y, X ≤ M (shallowWindow L m e) → Y ≤ M (outerWindow L m e) →
      chargeAt Ω (M (above 0)).commutant (join (M (above 0)).commutant X) Y < δ := by
  have he := ENNReal.tendsto_ofReal (tendsto_seriesCost d.sum)
  rw [ENNReal.ofReal_zero] at he
  obtain ⟨n,hn⟩ := (he.eventually_lt_const hδ).exists
  have hr := d.radius
  have hR : 0 < (4:ℝ)^n * R := by positivity
  have hM := div_pos (sq_pos_of_pos d.margin) (mul_pos two_pos hR)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hM)] with e h₀ h₁ h₂
  intro X Y hX hY
  have hx := (lt_div_iff₀' (mul_pos two_pos hR)).mp h₂
  exact (open_pair_le v hp d.margin h₀ h₁ hx hX hY).trans_lt
    ((d.bound n e h₀ h₁ hx).trans_lt hn)

include d in
theorem tendsto {ι : Type*} {l : Filter ι} {e : ι → ℝ}
    {X Y : ι → VonNeumannAlgebra H} (v : Vacuum Ω) (hp : PlanarLocal M)
    (he : Tendsto e l (𝓝[>] (0:ℝ)))
    (hX : ∀ᶠ n in l, X n ≤ M (shallowWindow L m (e n)))
    (hY : ∀ᶠ n in l, Y n ≤ M (outerWindow L m (e n))) :
    Tendsto (fun n => chargeAt Ω (M (above 0)).commutant
      (join (M (above 0)).commutant (X n)) (Y n)) l (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => (not_lt_of_ge zero_le h).elim,?_⟩
  intro δ hδ
  filter_upwards [hX,hY,he.eventually (d.uniform v hp hδ)] with i hx hy h
  exact h _ _ hx hy

end WindowSeries

/-- The same initial radius and fee schedule work for all widths and
margins. No geometry-dependent selection is needed. -/
def ThinControl (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) : Prop :=
  ∃ R g, ∀ {L m : ℝ}, 0 < m → 2*m < L → WindowSeries Ω M L m R g

end UniqueCFT.Entropy.Pulse
end
