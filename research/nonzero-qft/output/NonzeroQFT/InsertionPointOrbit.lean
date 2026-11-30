module

public import NonzeroQFT.InsertionDenseGram
public import NonzeroQFT.InsertionPointOrbitProbe

/-! The real point-word orbit of the midpoint insertion and its reflected symmetry. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open Filter OsterwalderSchraderAxiom
open scoped Topology InnerProductSpace

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}
variable {i : Fin 3} {t : ℝ} {k l : ℕ}
variable (D : Datum μ (coordinateFieldMirror i))
variable (hM : RepresentsFieldMoments μ M) (hK : HasMeasurableSeparatedDensity M K)
variable (hcont : ∀ n, ContinuousOn (K n) {x | Function.Injective x})
variable (ht : 0 < t)
variable (x : Config 2 k) (hx : ∀ a, 0 < x a i) (hxi : Function.Injective x)

/-- The real orbit vector obtained by prefixing the midpoint chain to the
forward-translated endpoint word. -/
def pointOrbit (N : ℕ) : Hilbert D := by
  let y := insertionPointCenters i t N x
  let Y := Fin.append (fun j => (coordinateFieldMirror i).reflect.symm (y j)) y
  have hsep : Function.Injective Y :=
    insertionPointCenters_injective_reflected_append i ht N hxi hx
  have hy : ∀ j, 0 < (coordinateFieldMirror i).level (y j) :=
    insertionPointCenters_pos i ht N hx
  have hY : ContinuousAt (K ((N + k) + (N + k))) Y :=
    (hcont _).continuousAt ((isOpen_setOf_injective_config 2 _).mem_nhds hsep)
  exact (exists_pointWord.{0} D hM hK hy hsep hY).choose

/-- The point-orbit vector has the reflected separated moment as its Gram square. -/
theorem inner_pointOrbit_self (N : ℕ) :
    ⟪pointOrbit D hM hK hcont ht x hx hxi N, pointOrbit D hM hK hcont ht x hx hxi N⟫_ℂ =
      (K ((N + k) + (N + k)) (Fin.append
        (fun j => (coordinateFieldMirror i).reflect.symm (insertionPointCenters i t N x j))
        (insertionPointCenters i t N x)) : ℂ) := by
  unfold pointOrbit
  exact (exists_pointWord.{0} D hM hK (insertionPointCenters_pos i ht N hx)
    (insertionPointCenters_injective_reflected_append i ht N hxi hx)
    ((hcont _).continuousAt ((isOpen_setOf_injective_config 2 _).mem_nhds
      (insertionPointCenters_injective_reflected_append i ht N hxi hx)))).choose_spec.1

/-- Each orbit vector is the point word of its transported center tuple. -/
theorem isPointWord_pointOrbit (N : ℕ) :
    IsPointWord D (insertionPointCenters i t N x) (pointOrbit D hM hK hcont ht x hx hxi N) := by
  apply isPointWord_of_tendsto
  intro f r hr hf
  unfold pointOrbit
  exact (exists_pointWord.{0} D hM hK (insertionPointCenters_pos i ht N hx)
    (insertionPointCenters_injective_reflected_append i ht N hxi hx)
    ((hcont _).continuousAt ((isOpen_setOf_injective_config 2 _).mem_nhds
      (insertionPointCenters_injective_reflected_append i ht N hxi hx)))).choose_spec.2
      f (fun a _ => r a) (fun _ => hr) (Eventually.of_forall hf)

/-- Powers of the smeared midpoint insertion on endpoint bump words converge
strongly to the point-orbit vector. The midpoint and endpoint radii can shrink
independently. -/
theorem tendsto_smear_pow_wordOfProbes_pointOrbit (N : ℕ)
    {ι : Type} {F : Filter ι} [F.NeBot] (ε : ι → ℝ)
    (hε : ∀ a, 0 < ε a) (hεt : ∀ a, ε a < t / 8) (hε₀ : Tendsto ε F (𝓝 0))
    (f : ι → Fin k → Probe (coordinateFieldMirror i)) (r : ι → Fin k → ℝ)
    (hr : ∀ j, Tendsto (fun a => r a j) F (𝓝 0))
    (hf : ∀ᶠ a in F, ∀ j, IsUnitBumpAt (f a j).val (x j) (r a j)) :
    Tendsto (fun a => ((smear D ht (hε a) (hεt a) ^ N) (word D (wordOfProbes (f a))) :
      Hilbert D)) F (𝓝 (pointOrbit D hM hK hcont ht x hx hxi N)) := by
  let fN (a : ι) := insertionPointProbes i ht (hε a) (hεt a) N (f a)
  let rN (a : ι) := Fin.append (fun _ : Fin N => ε a) (r a)
  have hrN : ∀ j, Tendsto (fun a => rN a j) F (𝓝 0) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · simpa only [rN, Fin.append_left] using hε₀
    · simpa only [rN, Fin.append_right] using hr j
  have hfN : ∀ᶠ a in F, ∀ j,
      IsUnitBumpAt (fN a j).val (insertionPointCenters i t N x j) (rN a j) := by
    filter_upwards [hf] with a ha j
    exact insertionPointProbes_isUnitBumpAt i ht (hε a) (hεt a) N (f a) ha j
  have hc := (isPointWord_pointOrbit D hM hK hcont ht x hx hxi N).tendsto fN rN hrN hfN
  apply hc.congr'
  filter_upwards with a
  rw [smear_pow_wordOfProbes]

private theorem exists_orbitProbeSequence {n : ℕ} (z : Config 2 n)
    (hz : ∀ j, 0 < z j i) {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℕ → ℝ, (∀ a, 0 < ε a) ∧ (∀ a, ε a ≤ c) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∃ f : ℕ → Fin n → Probe (coordinateFieldMirror i), ∀ a j,
        IsUnitBumpAt (f a j).val (z j) (ε a) := by
  obtain ⟨R, hR, hroom⟩ := (coordinateFieldMirror i).exists_positive_center_radius z hz
  let S := min R c
  have hS : 0 < S := lt_min hR hc
  let ε (a : ℕ) := S * (1 / 2 : ℝ) ^ a
  have hε (a : ℕ) : 0 < ε a := mul_pos hS (pow_pos (by norm_num) a)
  have hεS (a : ℕ) : ε a ≤ S :=
    mul_le_of_le_one_right hS.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hε₀ : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul S
  let f (a : ℕ) (j : Fin n) : Probe (coordinateFieldMirror i) :=
    Probe.ofUnitBumpAt (isUnitBumpAt_unitBumpTest (z j) (ε a) (hε a))
      (fun w hw => hroom j w (Metric.closedBall_subset_closedBall
        ((hεS a).trans (min_le_left _ _)) hw))
  exact ⟨ε, hε, fun a => (hεS a).trans (min_le_right _ _), hε₀, f,
    fun a j => isUnitBumpAt_unitBumpTest (z j) (ε a) (hε a)⟩

/-- The orbit starts at the point word of the original endpoint tuple. -/
theorem isPointWord_pointOrbit_zero :
    IsPointWord D x (pointOrbit D hM hK hcont ht x hx hxi 0) := by
  apply isPointWord_of_tendsto
  intro f r hr hf
  obtain ⟨ε, hε, hεR, hε₀, _, _⟩ := exists_orbitProbeSequence (i := i) x hx
    (c := t / 16) (by positivity)
  have hεt (a : ℕ) : ε a < t / 8 := (hεR a).trans_lt (by linarith)
  simpa only [pow_zero, one_apply_eq_self] using
    tendsto_smear_pow_wordOfProbes_pointOrbit D hM hK hcont ht x hx hxi
      0 ε hε hεt hε₀ f (fun a _ => r a) (fun _ => hr) (Eventually.of_forall hf)

/-- A bound uniform in the midpoint and endpoint smearing radii passes to the squared
norm of the point-orbit vector. -/
theorem norm_sq_pointOrbit_le_of_smeared_bound (N : ℕ) {r C : ℝ} (hr : 0 < r)
    (hbound : ∀ (ε : ℝ) (hε : 0 < ε) (hεt : ε < t / 8)
      (f : Fin k → Probe (coordinateFieldMirror i)),
      (∀ j, IsUnitBumpAt (f j).val (x j) (r / 4)) →
      ‖(smear D ht hε hεt ^ N) (word D (wordOfProbes f))‖ ^ 2 ≤ C) :
    ‖pointOrbit D hM hK hcont ht x hx hxi N‖ ^ 2 ≤ C := by
  obtain ⟨ε, hε, hεR, hε₀, f, hf⟩ :=
    exists_orbitProbeSequence x hx (c := min (r / 4) (t / 16)) (lt_min (by positivity) (by positivity))
  have hεt (a : ℕ) : ε a < t / 8 :=
    ((hεR a).trans (min_le_right _ _)).trans_lt (by linarith)
  have htend := tendsto_smear_pow_wordOfProbes_pointOrbit D hM hK hcont ht x hx hxi
    N ε hε hεt hε₀ f (fun a _ => ε a) (fun _ => hε₀) (Eventually.of_forall hf)
  apply le_of_tendsto (htend.norm.pow 2)
  filter_upwards with a
  rw [UniformSpace.Completion.norm_coe]
  exact hbound (ε a) (hε a) (hεt a) (f a)
    (fun j => (hf a j).mono ((hεR a).trans (min_le_left _ _)))

/-- Moving one insertion across the Gram pairing is valid on the real point
orbit. The two smeared powers used to prove the equality use the same midpoint
probe before both converge strongly. -/
theorem inner_pointOrbit_succ_left (y : Config 2 l) (hy : ∀ a, 0 < y a i)
    (hyi : Function.Injective y) (N P : ℕ) :
    ⟪pointOrbit D hM hK hcont ht x hx hxi (N + 1),
      pointOrbit D hM hK hcont ht y hy hyi P⟫_ℂ =
    ⟪pointOrbit D hM hK hcont ht x hx hxi N,
      pointOrbit D hM hK hcont ht y hy hyi (P + 1)⟫_ℂ := by
  obtain ⟨ε, hε, hεR, hε₀, F, hF⟩ := exists_orbitProbeSequence (i := i) (Fin.append x y)
    (Fin.addCases (fun j => by simpa only [Fin.append_left] using hx j)
      (fun j => by simpa only [Fin.append_right] using hy j)) (c := t / 16) (by positivity)
  have hεt (a : ℕ) : ε a < t / 8 := (hεR a).trans_lt (by linarith)
  let f (a : ℕ) (j : Fin k) := F a (Fin.castAdd l j)
  let g (a : ℕ) (j : Fin l) := F a (Fin.natAdd k j)
  have hf (a : ℕ) (j : Fin k) : IsUnitBumpAt (f a j).val (x j) (ε a) := by
    simpa only [f, Fin.append_left] using hF a (Fin.castAdd l j)
  have hg (a : ℕ) (j : Fin l) : IsUnitBumpAt (g a j).val (y j) (ε a) := by
    simpa only [g, Fin.append_right] using hF a (Fin.natAdd k j)
  have hleft (n : ℕ) := tendsto_smear_pow_wordOfProbes_pointOrbit D hM hK hcont ht x hx hxi
    n ε hε hεt hε₀ f (fun a _ => ε a) (fun _ => hε₀) (Eventually.of_forall hf)
  have hright (p : ℕ) := tendsto_smear_pow_wordOfProbes_pointOrbit D hM hK hcont ht y hy hyi
    p ε hε hεt hε₀ g (fun a _ => ε a) (fun _ => hε₀) (Eventually.of_forall hg)
  apply tendsto_nhds_unique ((hleft (N + 1)).inner (hright P))
  apply ((hleft N).inner (hright (P + 1))).congr'
  filter_upwards with a
  simp only [UniformSpace.Completion.inner_coe, pow_succ', mul_apply_eq_comp]
  exact (smear_isSymmetric D ht (hε a) (hεt a) _ _).symm

/-- All the left insertions can be moved to the right side of the Gram pairing. -/
theorem inner_pointOrbit_eq_add (y : Config 2 l) (hy : ∀ a, 0 < y a i)
    (hyi : Function.Injective y) (N P : ℕ) :
    ⟪pointOrbit D hM hK hcont ht x hx hxi N, pointOrbit D hM hK hcont ht y hy hyi P⟫_ℂ =
      ⟪pointOrbit D hM hK hcont ht x hx hxi 0,
        pointOrbit D hM hK hcont ht y hy hyi (N + P)⟫_ℂ := by
  induction N generalizing P with
  | zero => rw [Nat.zero_add]
  | succ N ih =>
      rw [inner_pointOrbit_succ_left D hM hK hcont ht x hx hxi y hy hyi N P, ih,
        Nat.add_succ, Nat.succ_add]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
