// Made once by flow emit, and never written again. This file is yours: write the body of image here.
package flows.shapes.bodies.called;

import flows.shapes.ImageInput;
import flows.shapes.Named;
import java.util.Optional;

/**
 * The relation node image of called. Give an empty Optional when there is no answer: the run then rests
 * at this node, unanswered. Until the body is written it throws, and so does a run that reaches it.
 */
public final class ImageBody {
    private ImageBody() {}

    public static Optional<Named> image(ImageInput input) {
        throw new UnsupportedOperationException("image of called has no body yet");
    }
}
