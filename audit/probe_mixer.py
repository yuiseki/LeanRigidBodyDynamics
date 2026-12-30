"""The audited mixer and controllers on small inputs. python audit/probe_mixer.py <checkout>"""
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(sys.argv[1])
sys.path[:0] = [str(ROOT / "sim")]
sys.dont_write_bytecode = True
import jax.numpy as jnp  # noqa: E402
from stampfly_fpv import config, vehicle as V  # noqa: E402

cfg = config.load(overrides=["setup=cardboard_table_short_measured"])
p = V.params_from_config(cfg["vehicle"])
out = {}
for vbat in (3.4, 3.8, 4.2):
    out[f"most a motor gives at {vbat} V [N]"] = round(float(V.duty_to_thrust(p, vbat)), 4)
R, Y = V.MAX_RP_TORQUE, V.MAX_YAW_TORQUE
inv = np.linalg.inv(np.array(V.mixer(p, 1.0, jnp.zeros(3)))[:, None] * [1, 0, 0, 0] +
                    np.stack([np.zeros(4)] + [np.array(V.mixer(p, 0.0, jnp.eye(3)[i])) for i in range(3)], 1))
for name, thrust, tau, vbat in (("full roll and pitch torque, half thrust", 0.336, (R, R, 0.0), 3.8),
                                ("full roll and pitch torque, a tenth of the thrust", 0.0672, (R, R, 0.0), 3.8),
                                ("full roll, pitch and yaw torque, full thrust", 0.672, (R, R, Y), 3.4),
                                ("full roll torque, no thrust", 0.0, (R, 0.0, 0.0), 3.8)):
    m = np.array(V.mixer_priority(p, thrust, jnp.array(tau), vbat))
    top = float(V.duty_to_thrust(p, vbat))
    real = inv @ np.clip(m, 0, top)
    out[name] = dict(motors=m.round(4).tolist(), top=round(top, 4), asked=[thrust, *tau], given_after_the_motors_limits=real.round(5).tolist())
print(json.dumps(out, indent=1))
