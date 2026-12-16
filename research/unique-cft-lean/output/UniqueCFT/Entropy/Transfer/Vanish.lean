module

public import UniqueCFT.Entropy.Transfer.Column

/-!
# Sequential decorrelation and uniform test bounds

Both the level of a finite reading and the lattice resolution may vary.
A bound on every sequence of invisible tests supplies a fixed level for
each target accuracy and all sufficiently late grids.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open Filter
open scoped Topology

variable {A H P : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (H n)]
    {p : ∀ n, A n → ℝ} {J : ∀ n, A n → H n → ℝ} {π : ∀ m n, A n → P m}

/-- A pair of tests at resolution n, with first observation level m. -/
def Invisible (p : ∀ n, A n → ℝ) (π : ∀ m n, A n → P m)
    (n m : ℕ) (f : A n → ℝ) : Prop :=
  (∀ a, |f a| ≤ 1) ∧ Centered (p n) (π m n) f

/-- Pairing with any bounded separated record tends to zero along every
sequence of successively finer observations and grids. -/
def Decorrelation (p : ∀ n, A n → ℝ) (J : ∀ n, A n → H n → ℝ)
    (π : ∀ m n, A n → P m) : Prop :=
  ∀ r m : ℕ → ℕ, Tendsto r atTop atTop → Tendsto m atTop atTop →
    ∀ f : ∀ n, A (r n) → ℝ, ∀ g : ∀ n, H (r n) → ℝ,
    (∀ n, Invisible p π (r n) (m n) (f n)) → (∀ n h, |g n h| ≤ 1) →
    Tendsto (fun n => ∑ a, ∑ h, J (r n) a h * f n a * g n h) atTop (𝓝 0)

theorem Decorrelation.eventually_test (h : Decorrelation p J π) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, TestBound (p n) (J n) (π m n) ε := by
  by_contra hbad
  have hx (k : ℕ) : ∃ m n : ℕ, k ≤ m ∧ k ≤ n ∧
      ∃ (f : A n → ℝ) (g : H n → ℝ), Invisible p π n m f ∧ (∀ i, |g i| ≤ 1) ∧
        ε < |∑ a, ∑ i, J n a i * f a * g i| := by
    by_contra hn
    apply hbad
    filter_upwards [eventually_ge_atTop k] with m hm
    filter_upwards [eventually_ge_atTop k] with n hr
    intro f g hf hg hc
    exact le_of_not_gt fun ht => hn ⟨m, n, hm, hr, f, g, ⟨hf, hc⟩, hg, ht⟩
  choose m r hm hr hx' using hx
  choose f g hf hg hx'' using hx'
  have ht := h r m (tendsto_atTop_mono hr tendsto_id)
    (tendsto_atTop_mono hm tendsto_id) f g hf hg
  obtain ⟨n, hn⟩ := (ht.abs.eventually_lt_const (by simpa using he : |(0 : ℝ)| < ε)).exists
  exact (hx'' n).not_ge hn.le

end UniqueCFT.Entropy.Transfer
end
