module

public import UniqueCFT.Lattice.Transfer.Full
public import UniqueCFT.Entropy.Transfer.Version
import Mathlib.Tactic.Positivity

/-!
# A single measurable density for joint and independent sampling
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Transfer Entropy.Kosaki Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology Classical

variable {Ω Ξ : Type*} [MeasurableSpace Ω] {m l : MeasurableSpace Ξ} [mΞ : MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : CriticalState} {Z : Ω → Ξ} {σ : ℕ → Ω → SpinConfiguration}
    {A B : ℕ → Finset Site}

private theorem bit_measurable {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : Measurable (fun z => decide (z ∈ s)) := by
  rw [show (fun z => decide (z ∈ s)) = fun z => if z ∈ s then true else false from
    funext fun z => by by_cases h : z ∈ s <;> simp [h]]
  exact Measurable.ite hs measurable_const measurable_const

omit mΞ in
private theorem prefix_measurable {t u : ℕ → Set Ξ} (ht : ∀ i, MeasurableSet[m] (t i))
    (hu : ∀ i, MeasurableSet[l] (u i)) (k : ℕ)
    (F : (Fin k → Bool) → (Fin k → Bool) → ℝ) :
    Measurable[m.prod l] (fun z : Ξ × Ξ =>
      F (fun i => decide (z.1 ∈ t i)) (fun i => decide (z.2 ∈ u i))) := by
  let _ := m.prod l
  have hm : @Measurable (Ξ × Ξ) Ξ (m.prod l) m Prod.fst :=
    Measurable.of_comap_le le_sup_left
  have hl : @Measurable (Ξ × Ξ) Ξ (m.prod l) l Prod.snd :=
    Measurable.of_comap_le le_sup_right
  have ha : Measurable (fun z : Ξ × Ξ => fun i : Fin k => decide (z.1 ∈ t i)) :=
    Measurable.of_eval fun i => bit_measurable (hm (ht i))
  have hb : Measurable (fun z : Ξ × Ξ => fun i : Fin k => decide (z.2 ∈ u i)) :=
    Measurable.of_eval fun i => bit_measurable (hl (hu i))
  exact (measurable_of_finite (Function.uncurry F)).comp (ha.prodMk hb)

variable {hZ : MeasurePreserving Z P ρ}

omit [IsProbabilityMeasure ρ] in
theorem Endpoint.represented (r : Endpoint ν σ hZ A) (s : Endpoint ν σ hZ B)
    (hr : ∀ i, MeasurableSet[m] (r.event i)) (hs : ∀ i, MeasurableSet[l] (s.event i))
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure) (k : ℕ) :
    (r.labels s hσ k).reading.represented (sameSample hσ A B) (m.prod l)
      (fun ω => (Z ω, Z ω)) (fun z => (Z z.1, Z z.2)) := by
  let F : (Fin k → Bool) → (Fin k → Bool) → ℝ := density (r.labels s hσ k).reading.table
  refine ⟨_, prefix_measurable hr hs k F, ?_, ?_⟩
  · filter_upwards [r.stable, s.stable] with ω h₁ h₂
    filter_upwards [h₁ k, h₂ k] with n hn hn'
    exact congrArg₂ F hn hn'
  filter_upwards [(r.labels s hσ k).stable] with z hz
  filter_upwards [hz] with n hn
  exact congrArg₂ F hn.1 hn.2.1

theorem Endpoint.common_version (r : Endpoint ν σ hZ A) (s : Endpoint ν σ hZ B)
    (hr : ∀ i, MeasurableSet[m] (r.event i)) (hs : ∀ i, MeasurableSet[l] (s.event i))
    (hσ : ∀ n, MeasurePreserving (σ n) P ν.val.toMeasure)
    {g : CubicSeparation A B}
    (ha : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ P Z A g.wall ε))
    (hb : ∀ ε : ℝ, 0 < ε → Nonempty (Sensor ν σ P Z B g.wall ε))
    {u : Lp ℝ 2 P} {v : Lp ℝ 2 (P.prod P)}
    (hu : Tendsto (fun n => (sameSample hσ A B n).lift (density (pair ν.val (A n) (B n))))
      atTop (𝓝 u))
    (hv : Tendsto (fun n => ((Copies.product hσ).draw ν A B n).lift
      (density (pair ν.val (A n) (B n)))) atTop (𝓝 v)) :
    CommonVersion (m.prod l) (fun ω => (Z ω, Z ω)) (fun z => (Z z.1, Z z.2)) u v := by
  obtain ⟨d, C, _, hC, hc⟩ := exists_joint_bound.{0,0} ν g.ratio g.ratio_pos
  have hlate := (g.diverges.eventually (eventually_ge_atTop d)).and g.geometry
  have hcr : ∀ᶠ n in atTop, CrossRatioBound (pair ν.val (A n) (B n)) C := by
    filter_upwards [hlate] with n hn
    exact (hc _ _ _ hn.1 hn.2.1 _ _ hn.2.2.1 hn.2.2.2).1
  refine common_version_of_readings (sameSample hσ A B) ((Copies.product hσ).draw ν A B)
    (fun _ => pair_nonneg ν.val) (fun _ => sum_pair ν.val _ _) (zero_le_one.trans hC)
    hcr ?_ hu hv
  intro δ hδ
  let ε := δ / (4 * C^2)
  have he : 0 < ε := by unfold ε; positivity
  have h₁ := decorrelation_of_sensors hZ hσ r.invisible ha
  have h₂ := decorrelation_of_sensors hZ hσ s.invisible hb
  obtain ⟨k, hk, hk'⟩ := ((h₁.eventually_test he).and (h₂.eventually_test he)).exists
  refine ⟨(r.labels s hσ k).reading, r.represented s hr hs hσ k, ?_⟩
  filter_upwards [hlate, hk, hk'] with n hn hm hm'
  have hrow (U V : Finset Site) : row (pair ν.val U V) = atom ν U :=
    funext fun a => row_pair ν.val V a
  have h := (hc _ _ _ hn.1 hn.2.1 _ _ hn.2.2.1 hn.2.2.2).2 (r.label k n) (s.label k n) ε
  rw [hrow, hrow] at h
  exact (h hm hm').trans_eq (mul_div_cancel₀ _ (by positivity))

end UniqueCFT.Transfer
end
