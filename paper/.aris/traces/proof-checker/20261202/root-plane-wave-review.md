# Plane-wave source review

PASS for `TongWorld/PlaneWaveDispersion.lean`, SHA-256 `9d611b621f2c95c26cdf7aa1be29a20c9a99373ce1101243c4b4a91ed7901bd2`.

Read the actual derivative, gauge and iff proofs. The linear phase derivative is built from coordinate projections. Differentiating the actual cosine twice gives the wave-operator factor. Necessity evaluates the PDE at the origin, where the nonzero amplitude rules out a vacuous zero mode. The transverse polarization sum derives the actual Lorenz gauge; the checked Maxwell decomposition then connects the actual field PDE to that null condition. The Minkowski specialization derives the displayed squared-frequency relation using a nonzero c.

The result is a mode dispersion theorem in constant diagonal coordinates. It does not establish finite propagation of arbitrary initial data, a curved-space wavefront theorem, or behavior in a material medium. These broader claims are not asserted by the source.

Compiler metadata is preserved separately in the adjacent JSON. Root's final combined build will check this exact source with the other modules.
