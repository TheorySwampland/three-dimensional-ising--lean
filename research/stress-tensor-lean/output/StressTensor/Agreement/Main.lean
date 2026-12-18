module

public import StressTensor.Agreement.Bound
public import StressTensor.Moving

/-! Agreement at separation from the full moving-site limit. A compact
set admits a uniform bound because arbitrarily large samples on it would
give a divergent moving-site family. No rate or amplitude is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {m : ℕ}

/-- A discrete family of bad samples can be inserted along positive real
meshes. If a mesh repeats, every possible representative eventually lies
beyond each fixed initial segment. -/
private theorem insert_samples {u : ℕ → ℝ} (hu : ∀ n, 0 < u n)
    {r : ℕ → Node m} {p : Position m} (hr : Tendsto (fun n => locate (u n) (r n)) atTop (𝓝 p)) :
    ∃ v : ℝ → Node m, Tendsto (fun a => locate a (v a)) (𝓝[>] 0) (𝓝 p) ∧
      ∀ N : ℕ, ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.range u →
        ∃ n ≥ N, u n = a ∧ v a = r n := by
  classical
  let v (a : ℝ) := if h : a ∈ Set.range u then r h.choose else select a p
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hv (N : ℕ) : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ∈ Set.range u →
      ∃ n ≥ N, u n = a ∧ v a = r n := by
    have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range N, a < u n :=
      (eventually_all_finset _).mpr fun n _ => ht.eventually_lt_const (hu n)
    filter_upwards [he] with a ha h
    refine ⟨h.choose, ?_, h.choose_spec, by simp only [v, dite_eq_left h]⟩
    exact le_of_not_gt fun hlt => (ha _ (Finset.mem_range.mpr hlt)).ne h.choose_spec.symm
  refine ⟨v, Metric.tendsto_nhds.mpr fun ε hε => ?_, hv⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hr ε hε)
  filter_upwards [hv N, Metric.tendsto_nhds.mp (locate_tendsto p) ε hε] with a ha h
  by_cases he : a ∈ Set.range u
  · obtain ⟨n, hn, hu', hv'⟩ := ha he
    rw [hv', ← hu']
    exact hN n hn
  simpa only [v, dite_eq_right he] using h

theorem compact_bound {S : Set (Position m)} (hS : IsCompact S)
    (F : ℝ → Node m → ℝ)
    (h : ∀ p ∈ S, ∀ v : ℝ → Node m,
      Tendsto (fun a => locate a (v a)) (𝓝[>] 0) (𝓝 p) →
      ∃ L : ℝ, Tendsto (fun a => F a (v a)) (𝓝[>] 0) (𝓝 L)) :
    ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ r : Node m, locate a r ∈ S → |F a r| ≤ C := by
  by_contra hn
  obtain ⟨d, _, hd, hd0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have bad (n : ℕ) : ∃ a, 0 < a ∧ a < d n ∧
      ∃ r : Node m, locate a r ∈ S ∧ (n : ℝ) < |F a r| := by
    by_contra hnone
    refine hn ⟨n, ?_⟩
    filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const (hd n)] with a ha hlt r hr
    exact le_of_not_gt fun hl => hnone ⟨a, ha, hlt, r, hr, hl⟩
  choose a ha ha' r hr hr' using bad
  have ha0 : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun n => (ha n).le) (fun n => (ha' n).le) hd0,
      Eventually.of_forall ha⟩
  obtain ⟨p, hp, b, hmono, hconv⟩ := hS.tendsto_subseq hr
  obtain ⟨v, hv, hbad⟩ := insert_samples (u := a ∘ b) (r := r ∘ b) (fun n => ha (b n)) hconv
  obtain ⟨L, hL⟩ := h p hp v hv
  obtain ⟨N, hN⟩ := exists_nat_gt |L|
  have ha₁ := ha0.comp hmono.tendsto_atTop
  obtain ⟨k, hk, hv'⟩ := (ha₁.eventually ((hbad N).and
    (hL.abs.eventually_lt_const hN))).exists
  obtain ⟨n, hn, he, hvn⟩ := hk (Set.mem_range_self k)
  rw [hvn, ← he] at hv'
  exact (hr' (b n)).not_ge (hv'.le.trans (by exact_mod_cast hn.trans (hmono.id_le n)))

/-- Moving-site convergence entails the required local bounds, including
on compact sets containing configurations tied in some coordinates. -/
theorem component_bound (hK : MovingLimit ν z ℓ K) : ComponentBound ν z ℓ := by
  intro m S hS hs i j
  refine compact_bound hS (fun a r =>
    latticeMoment ν z ℓ a ![r.1] r.2 ![Matrix.single i j 1]) ?_
  intro p hp v hv
  refine ⟨_, hK 1 m ![p.1] p.2 (hs p hp) ![Matrix.single i j 1]
    (fun a => ![(v a).1]) (fun a => (v a).2) ?_ (tendsto_pi_nhds.mp hv.snd_nhds)⟩
  intro k
  rw [Subsingleton.elim k 0]
  exact hv.fst_nhds

/-- The one-stress kernel represents the same insertion as the limit
with magnetic contacts on the whole separated test domain. -/
theorem of_moving {T : StressInsertion}
    (hsm : HasSmearedLimit ν z ℓ T) (hK : MovingLimit ν z ℓ T.kernel) :
    AgreesAtSeparation T :=
  agreement_of_bound hsm hK.separated (component_bound hK)

end StressTensor.Agreement
end
