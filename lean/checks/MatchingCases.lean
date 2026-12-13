import Problem16

open Problem16

-- Paper edges 12,34,56. Lean uses the translated endpoints 0 through 5.
example : WeakShape 0 1 2 3 4 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : StrongShape 0 1 2 3 4 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 12,35,46. Lean uses the translated endpoints 0 through 5.
example : WeakShape 0 1 2 4 3 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : StrongShape 0 1 2 4 3 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 12,36,45. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 1 2 5 3 4 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 1 2 5 3 4 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 13,24,56. Lean uses the translated endpoints 0 through 5.
example : WeakShape 0 2 1 3 4 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : StrongShape 0 2 1 3 4 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 13,25,46. Lean uses the translated endpoints 0 through 5.
example : WeakShape 0 2 1 4 3 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 2 1 4 3 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 13,26,45. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 2 1 5 3 4 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 2 1 5 3 4 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 14,23,56. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 3 1 2 4 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 3 1 2 4 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 14,25,36. Lean uses the translated endpoints 0 through 5.
example : WeakShape 0 3 1 4 2 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : StrongShape 0 3 1 4 2 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 14,26,35. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 3 1 5 2 4 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 3 1 5 2 4 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 15,23,46. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 4 1 2 3 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 4 1 2 3 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 15,24,36. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 4 1 3 2 5 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 4 1 3 2 5 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 15,26,34. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 4 1 5 2 3 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 4 1 5 2 3 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 16,23,45. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 5 1 2 3 4 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 5 1 2 3 4 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 16,24,35. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 5 1 3 2 4 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 5 1 3 2 4 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide

-- Paper edges 16,25,34. Lean uses the translated endpoints 0 through 5.
example : ¬ WeakShape 0 5 1 4 2 3 := by
  rw [weakShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
example : ¬ StrongShape 0 5 1 4 2 3 := by
  rw [strongShape_iff_patterns]
  simp only [Pattern.shape, increasingSix]
  decide
