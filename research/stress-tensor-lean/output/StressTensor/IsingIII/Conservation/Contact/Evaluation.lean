module

public import StressTensor.IsingIII.Conservation.Contact.Pattern

/-! # Matching ordinary and matrix evaluations away from a probe -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.Conservation.Lattice

variable {N m : ℕ} [NeZero N] {β : ℝ} {g : Test N} {t : ZMod N}
  {a : Site N} {F : Reading}

/-- Unnormalised Gibbs evaluation with a fixed external test. -/
def evaluate (β : ℝ) (g : Test N) (F : Path N → ℝ) : ℂ :=
  (total β (fun X => factors g X * F X) : ℂ)

theorem eval_sum {ι : Type} (s : Finset ι) (f : ι → Path N → ℝ) :
    evaluate β g (fun X => ∑ i ∈ s, f i X) = ∑ i ∈ s, evaluate β g (f i) := by
  simp only [evaluate, total, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  exact Finset.sum_comm

theorem eval_scale (c : ℝ) (F : Path N → ℝ) :
    evaluate β g (fun X => c * F X) = (c : ℂ) * evaluate β g F := by
  unfold evaluate
  simp only [mul_left_comm (factors g _) c, total_scale β c, Complex.ofReal_mul]

theorem eval_sub (F H : Path N → ℝ) :
    evaluate β g (fun X => F X - H X) = evaluate β g F - evaluate β g H := by
  simp only [evaluate, total, mul_sub, sub_mul, Finset.sum_sub_distrib, Complex.ofReal_sub]

/-- The matrix evaluation is defined also for tests meeting the reading. -/
def Slice.atReading (L : Slice N β) (g : Test N) (m : ℕ) (F : Reading) (p : Point N) : ℂ :=
  L.pair (p.1 - (m : ZMod N)) g (L.insert m F p.2)

theorem Slice.eval_at (L : Slice N β) (hN : 1 < N) (hL : length m ≤ N)
    (h : Reads (cube m) F) {p : Point N}
    (hg : Avoids g (p.1 - (m : ZMod N)) (length m) p.2 (reach m)) :
    evaluate β g (fun X => F (sample p X)) = L.atReading g m F p := by
  have he : center m (p.1 - (m : ZMod N)) p.2 = p := by simp [center]
  rw [Slice.atReading, L.pair_insert hN hL h hg, he]
  rfl

omit [NeZero N] in
theorem center_time (m : ℕ) (t : ZMod N) (a : Site N) :
    center m t a + wrap N (axis 0) = center m (t+1) a := by
  ext <;> simp [center, wrap, axis, add_right_comm t (m : ZMod N) 1]

omit [NeZero N] in
theorem center_first (m : ℕ) (t : ZMod N) (a : Site N) :
    center m t a + wrap N (axis 1) = center m t (a + (1, 0)) := by
  ext <;> simp [center, wrap, axis]

omit [NeZero N] in
theorem center_second (m : ℕ) (t : ZMod N) (a : Site N) :
    center m t a + wrap N (axis 2) = center m t (a + (0, 1)) := by
  ext <;> simp [center, wrap, axis]

theorem eval_divergence (β : ℝ) (g : Test N) (J : Fin 3 → Reading) (p : Point N) :
    evaluate β g (fun X => divergence J (sample p X)) =
      ∑ i : Fin 3, (evaluate β g (fun X => J i (sample (p + wrap N (axis i)) X)) -
        evaluate β g (fun X => J i (sample p X))) := by
  unfold divergence
  simp only [translate_sample]
  rw [eval_sum _ (fun i X => J i (sample (p + wrap N (axis i)) X) - J i (sample p X))]
  exact Finset.sum_congr rfl fun _ _ => eval_sub _ _

theorem observes_exterior (a : Site N) (hg : ∀ j : ℕ, j < length m → g (t+j) = fun _ => 1) :
    Observes (block (center m t a) m)ᶜ (factors g) := by
  intro X Y h
  apply Finset.prod_congr rfl
  intro s _
  by_cases hs : ∃ j : ℕ, j < length m ∧ s = t+j
  · obtain ⟨j, hj, rfl⟩ := hs
    rw [hg j hj]
  have he : X s = Y s := by
    funext b
    apply h (s, b)
    rintro ⟨p, hp, hsp⟩
    apply hs
    refine ⟨clock m p, clock_lt hp, ?_⟩
    rw [clock_cast hp]
    exact congrArg Prod.fst hsp
  rw [he]

omit [NeZero N] in
theorem avoids_one {k r : ℕ} (hg : ∀ j : ℕ, j < k → g (t+j) = fun _ => 1) :
    Avoids g t k a r := by
  intro j hj
  rw [hg j hj]
  exact fun _ _ _ => rfl

end StressTensor.IsingIII.Conservation.Lattice
