# Heat saddle source review

Reviewer: /root/tongworld_time_geometry. Status: PASS actual mathematical statements. SHA-256: `eb4019cf25bcd435cbd6aea567989cacdac61a0a47159e1eef8cc334b30f12eb`.

The scale is the explicit `heatSaddle` from the checked unique-minimum result. The proof rewrites its exact quotient by distance, then takes the real limit using c/r→0 and continuity of sqrt. For the cost limit, strict positivity of a and b supplies a positive scale ratio and hence divergence of the minimizing scale. The logarithmic term is rigorously sublinear via log(s)/s→0, multiplied by the scale ratio. Actual positivity of the saddle justifies cancellation. The cost terms converge to a/C+bC=√(4ba), with no Laplace-integral asymptotic assumed. This correctly complements the separate actual Green-integral theorem.

Scope detail: the first quotient-limit statement permits arbitrary a and c, so it is an algebraic limit of the explicit scale expression there. Its interpretation as a global minimizing scale uses the positive kinetic/killing and nonnegative logarithmic-weight hypotheses of the separate minimum theorem, present in the second limit statement. The first theorem's informal comment could make that conditional interpretation explicit. No theorem defect found.


Comment closeout: the final source was re-read in full. Only the first theorem's explanatory comment changed, now explicitly limiting the minimizer interpretation to a>0, b>0, c≥0. The theorem statements and proof bodies match the reviewed version. Scope note resolved. Current SHA-256: `9cb0b2af39f94d29def4646cff930632e6e8fcae484979117f2f86649fb6ce83`. PASS.
